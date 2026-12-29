// Added in the fork github.com/develar/tsrs, 2026-12-29: globals merged by name (`Program::deferred_globals`).
// Not in Go: `Program::deferred_globals`. A checker of a program that defers its declaration files answers as one of the
// whole program does, in whatever order it is asked, and no file is given that declares nothing it looked up.

use std::sync::{Arc, Mutex};

use rustc_hash::FxHashMap;
use tsrs_ast::{self as ast, Node, SourceFile};
use tsrs_checker::{self as checker, DeferredGlobals, FileOrder};
use tsrs_core::tspath::Path;
use tsrs_core::{CompilerOptions, ModuleKind, P, ResolutionMode};
use tsrs_module::{ModeAwareCache, ResolvedModule};
use tsrs_modulespecifiers::ModuleSpecifierGenerationHost;
use tsrs_tsoptions::{
    self as tsoptions, ParseConfigHost, ParsedCommandLine, SourceOutputAndProjectReference,
};
use tsrs_vfs::{FS, bundled, vfstest};

use tsrs_compiler::{Context, Program, ProgramOptions, new_compiler_host, new_program};

struct ParseConfigHostImpl {
    fs: Arc<dyn FS>,
}

impl ParseConfigHost for ParseConfigHostImpl {
    fn fs(&self) -> &dyn FS {
        &*self.fs
    }
    fn get_current_directory(&self) -> &'static str {
        "/"
    }
}

/// `base` with every declaration file deferred that may be.
struct Deferring {
    base: &'static Program,
    read: &'static [P<SourceFile>],
    deferred: Vec<(usize, P<SourceFile>)>,
    /// Whether `read` lacks the scripts an import leads to, and the program says their order.
    by_import: bool,
    /// The files given, and `*` for all of them.
    given: Mutex<Vec<String>>,
}

fn declares(file: P<SourceFile>, name: &str) -> bool {
    let global_block = |module_name: &P<Node>| {
        let module = module_name.parent().unwrap();
        ast::is_global_scope_augmentation(module)
            && module.symbol().and_then(|s| s.exports()).is_some_and(|t| t.has(name))
    };
    !ast::is_external_or_common_js_module(file) && file.locals().is_some_and(|t| t.has(name))
        || file.global_exports().is_some_and(|t| t.has(name))
        || file.module_augmentations().iter().any(global_block)
}

/// Whether a file has to be read from the start.
fn stays(file: P<SourceFile>) -> bool {
    !file.is_declaration_file()
        || !file.pattern_ambient_modules().is_empty()
        || file
            .module_augmentations()
            .iter()
            .any(|name| !ast::is_global_scope_augmentation(name.parent().unwrap()))
}

impl Deferring {
    fn new(base: &'static Program, by_import: bool) -> &'static Deferring {
        let files = checker::Program::source_files(base).iter().copied().enumerate();
        let files = files.filter(|(_, file)| {
            !by_import || file.is_declaration_file() || file.file_name() == "/main.ts"
        });
        let (read, deferred): (Vec<_>, Vec<_>) = files.partition(|&(_, file)| stays(file));
        let read = Vec::leak(read.into_iter().map(|(_, file)| file).collect());
        Box::leak(Box::new(Deferring { base, read, deferred, by_import, given: Mutex::default() }))
    }

    fn place(&self, file: P<SourceFile>) -> Option<usize> {
        checker::Program::source_files(self.base).iter().position(|&f| f == file)
    }

    fn given(&self) -> Vec<String> {
        self.given.lock().unwrap().clone()
    }
}

impl DeferredGlobals for Deferring {
    fn declaring(&self, name: &str) -> Vec<(usize, P<SourceFile>)> {
        let found: Vec<_> =
            self.deferred.iter().copied().filter(|&(_, file)| declares(file, name)).collect();
        self.given.lock().unwrap().extend(found.iter().map(|(_, f)| f.file_name().to_string()));
        // The order they are given in does not matter.
        found.into_iter().rev().collect()
    }

    fn all(&self) -> Vec<(usize, P<SourceFile>)> {
        self.given.lock().unwrap().push("*".to_string());
        self.deferred.clone()
    }

    fn index_of(&self, file: P<SourceFile>) -> Option<usize> {
        self.place(file).filter(|_| {
            self.read.contains(&file) || self.deferred.iter().any(|&(_, deferred)| deferred == file)
        })
    }
}

impl FileOrder for Deferring {
    fn compare(&self, a: P<SourceFile>, b: P<SourceFile>) -> std::cmp::Ordering {
        self.place(a).cmp(&self.place(b))
    }
}

impl checker::Program for Deferring {
    fn source_files(&self) -> &'static [P<SourceFile>] {
        self.read
    }

    fn deferred_globals(&self) -> Option<&dyn DeferredGlobals> {
        Some(self)
    }

    fn file_order(&self) -> Option<&dyn FileOrder> {
        self.by_import.then_some(self)
    }

    fn options(&self) -> P<CompilerOptions> {
        checker::Program::options(self.base)
    }

    fn bind_source_files(&self) {
        checker::Program::bind_source_files(self.base)
    }

    fn file_exists(&self, file_name: &str) -> bool {
        checker::Program::file_exists(self.base, file_name)
    }

    fn get_source_file(&self, file_name: &str) -> Option<P<SourceFile>> {
        checker::Program::get_source_file(self.base, file_name)
    }

    fn get_source_file_for_resolved_module(&self, file_name: &str) -> Option<P<SourceFile>> {
        checker::Program::get_source_file_for_resolved_module(self.base, file_name)
    }

    fn get_emit_module_format_of_file(&self, source_file: P<SourceFile>) -> ModuleKind {
        checker::Program::get_emit_module_format_of_file(self.base, source_file)
    }

    fn get_emit_syntax_for_usage_location(
        &self,
        source_file: P<SourceFile>,
        usage_location: P<Node>,
    ) -> ResolutionMode {
        checker::Program::get_emit_syntax_for_usage_location(self.base, source_file, usage_location)
    }

    fn get_implied_node_format_for_emit(&self, source_file: P<SourceFile>) -> ModuleKind {
        checker::Program::get_implied_node_format_for_emit(self.base, source_file)
    }

    fn get_resolved_module(
        &self,
        current_source_file: P<SourceFile>,
        module_reference: &str,
        mode: ResolutionMode,
    ) -> Option<P<ResolvedModule>> {
        checker::Program::get_resolved_module(
            self.base,
            current_source_file,
            module_reference,
            mode,
        )
    }

    fn get_resolved_modules(&self) -> &FxHashMap<Path, ModeAwareCache<P<ResolvedModule>>> {
        checker::Program::get_resolved_modules(self.base)
    }

    fn get_packages_map(&self) -> &FxHashMap<String, bool> {
        checker::Program::get_packages_map(self.base)
    }

    fn get_source_file_meta_data(&self, path: &Path) -> ast::SourceFileMetaData {
        checker::Program::get_source_file_meta_data(self.base, path)
    }

    fn get_jsx_runtime_import_specifier(&self, path: &Path) -> (String, Option<P<Node>>) {
        checker::Program::get_jsx_runtime_import_specifier(self.base, path)
    }

    fn get_import_helpers_import_specifier(&self, path: &Path) -> Option<P<Node>> {
        checker::Program::get_import_helpers_import_specifier(self.base, path)
    }

    fn source_file_may_be_emitted(&self, source_file: P<SourceFile>, force_dts_emit: bool) -> bool {
        checker::Program::source_file_may_be_emitted(self.base, source_file, force_dts_emit)
    }

    fn is_source_file_default_library(&self, path: &Path) -> bool {
        checker::Program::is_source_file_default_library(self.base, path)
    }

    fn get_project_reference_from_output_dts(
        &self,
        path: &Path,
    ) -> Option<P<SourceOutputAndProjectReference>> {
        checker::Program::get_project_reference_from_output_dts(self.base, path)
    }

    fn get_project_reference_from_source(
        &self,
        path: &Path,
    ) -> Option<P<SourceOutputAndProjectReference>> {
        checker::Program::get_project_reference_from_source(self.base, path)
    }

    fn get_redirect_for_resolution(&self, file: P<SourceFile>) -> Option<P<ParsedCommandLine>> {
        checker::Program::get_redirect_for_resolution(self.base, file)
    }

    fn common_source_directory(&self) -> String {
        checker::Program::common_source_directory(self.base)
    }

    fn use_case_sensitive_file_names(&self) -> bool {
        checker::Program::use_case_sensitive_file_names(self.base)
    }

    fn get_current_directory(&self) -> String {
        checker::Program::get_current_directory(self.base)
    }

    fn get_default_resolution_mode_for_file(&self, file: P<SourceFile>) -> ResolutionMode {
        checker::Program::get_default_resolution_mode_for_file(self.base, file)
    }

    fn get_mode_for_usage_location(
        &self,
        file: P<SourceFile>,
        module_specifier: P<Node>,
    ) -> ResolutionMode {
        checker::Program::get_mode_for_usage_location(self.base, file, module_specifier)
    }

    fn as_module_specifier_generation_host(&self) -> &dyn ModuleSpecifierGenerationHost {
        checker::Program::as_module_specifier_generation_host(self.base)
    }
}

const UNUSED: &str = "/node_modules/@types/unused/index.d.ts";

const PACKAGES: &[(&str, &str)] = &[
    // Augments an interface of the library, in a script and in a `declare global`.
    (
        "/node_modules/@types/a/index.d.ts",
        "interface Array<T> { fromA(): T; }\ndeclare function over(x: string): 'a';\ndeclare namespace Space { const a: 1; }\ninterface Ordered { which(): 'a'; }\ninterface Both { a: 7; }",
    ),
    (
        "/node_modules/@types/b/index.d.ts",
        "export {};\ndeclare global { interface Array<T> { fromB(): Set<T>; } function over(x: number): 'b'; namespace Space { const b: 2; } interface OnlyB { b: Inner; both: Both; } interface Both { b: 8; } interface Inner { deep: 3; } var fromBlock: OnlyB; }",
    ),
    (
        "/node_modules/@types/umd/index.d.ts",
        "export as namespace Umd;\nexport declare const version: 'umd';\nexport declare const arrow: (umd: string) => void;",
    ),
    (
        "/node_modules/@types/scoped/index.d.ts",
        "declare const scoped: 4;\ndeclare var reachable: 5;\ninterface Ordered { which(): 'scoped'; }",
    ),
    (
        "/node_modules/@types/ambient/index.d.ts",
        "declare module 'ambient' { export const it: OnlyB; }",
    ),
    (
        "/node_modules/@types/pattern/index.d.ts",
        "declare module '*.css' { const css: 6; export default css; }",
    ),
    // A block in an ambient module sees what another file adds to that module.
    (
        "/node_modules/@types/nested/index.d.ts",
        "/// <reference path=\"more.d.ts\" />\ndeclare module 'nested' { global { interface Nested { sibling: Sibling; } var nested: Nested; } }",
    ),
    (
        "/node_modules/@types/nested/more.d.ts",
        "declare module 'nested' { export type Sibling = { deep: 10 }; }",
    ),
    (UNUSED, "interface NobodyAsks { x: 1; }"),
];

/// The type of each variable of `main` and its errors, asked from the first variable or from the last.
fn answers(program: &'static dyn checker::Program, backwards: bool) -> Vec<(String, String)> {
    let mut c = checker::new_checker(program);
    let file = program.get_source_file("/main.ts").unwrap();
    let mut variables: Vec<P<Node>> = file
        .statements()
        .nodes()
        .iter()
        .filter(|s| ast::is_variable_statement(**s))
        .flat_map(|s| {
            let list = s.as_variable_statement().declaration_list;
            list.as_variable_declaration_list().declarations.nodes().iter().copied()
        })
        .collect();
    if backwards {
        variables.reverse();
    }
    let mut found: Vec<(String, String)> = variables
        .into_iter()
        .map(|v| {
            let name = v.name().unwrap();
            let t = c.get_type_at_location(name);
            (name.text().to_string(), c.type_to_string_exported(t))
        })
        .collect();
    found.sort();
    found
}

/// Checks `main` in the whole program and in one that defers, in both orders: the answers, and the files given.
fn check(main: &str) -> (Vec<(String, String)>, Vec<String>) {
    check_with(main, &[])
}

/// `check` with the scripts `others`, which `main` imports.
fn check_with(main: &str, others: &[(&str, &str)]) -> (Vec<(String, String)>, Vec<String>) {
    let config = r#"{"compilerOptions": {"strict": true, "noEmit": true, "target": "es2022", "lib": ["es2022", "dom"], "types": ["*"]}, "files": ["main.ts"]}"#;
    let mut files = vec![("/main.ts", main), ("/tsconfig.json", config)];
    files.extend_from_slice(PACKAGES);
    files.extend_from_slice(others);
    let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(Arc::new(vfstest::from_map(files, true))));
    let host = new_compiler_host("/", Arc::clone(&fs), &bundled::lib_path(), None, None, None);
    let config_host: &'static ParseConfigHostImpl = Box::leak(Box::new(ParseConfigHostImpl { fs }));
    let (parsed, errors) = tsoptions::get_parsed_command_line_of_config_file(
        "/tsconfig.json",
        None,
        None,
        config_host,
        None,
    );
    assert_eq!(errors.len(), 0);
    let options = ProgramOptions::new(P::new(parsed.unwrap()), host);
    let program: &'static Program =
        Box::leak(Box::new(new_program(&Context::default(), options).unwrap()));
    program.bind_source_files();
    assert!(program.get_source_file(UNUSED).is_some(), "the packages are of the program");
    let whole = answers(program, false);
    let mut given = Vec::new();
    for backwards in [false, true] {
        assert_eq!(answers(program, backwards), whole);
        for by_import in [false, true] {
            let deferring = Deferring::new(program, by_import);
            let found = answers(deferring, backwards);
            assert_eq!(found, whole, "backwards: {backwards}, by import: {by_import}");
            given.extend(deferring.given());
        }
    }
    (whole, given)
}

fn type_of<'a>(found: &'a [(String, String)], name: &str) -> &'a str {
    &found.iter().find(|(n, _)| n == name).unwrap().1
}

#[test]
fn globals_are_merged_from_all_files_that_declare_them_and_no_other_is_read() {
    let (found, given) = check(
        "const fromA = [1].fromA(); const fromB = ['x'].fromB(); const mapped = [1].map(String);
const first = over('x'); const second = over(1);
const a = Space.a; const b = Space.b;
const block = fromBlock.b.deep;
const nothing = undefined; const which = (null! as Ordered).which();
const both = fromBlock.both.a; const nestedIn = nested.sibling.deep;",
    );
    assert_eq!(type_of(&found, "fromA"), "number");
    assert_eq!(type_of(&found, "fromB"), "Set<string>");
    assert_eq!(type_of(&found, "mapped"), "string[]");
    assert_eq!((type_of(&found, "first"), type_of(&found, "second")), ("\"a\"", "\"b\""));
    assert_eq!((type_of(&found, "a"), type_of(&found, "b")), ("1", "2"));
    assert_eq!(type_of(&found, "block"), "3");
    // Looked up from inside the block that declares the other part.
    assert_eq!(type_of(&found, "both"), "7");
    assert_eq!(type_of(&found, "nestedIn"), "10");
    // The overload of the later file comes first.
    assert_eq!(type_of(&found, "which"), "\"scoped\"");
    for unread in ["*", UNUSED, "bundled:///libs/lib.dom.d.ts"] {
        assert!(!given.iter().any(|f| f == unread), "{unread} was read");
    }
}

#[test]
fn modules_and_umd_names_are_found_by_name() {
    let (found, given) = check(
        "import { it } from 'ambient'; import css from './x.css';
const ambient = it.b; const style = css; const umd: typeof Umd.version = null!;",
    );
    assert_eq!(type_of(&found, "ambient"), "Inner");
    assert_eq!(type_of(&found, "style"), "6");
    assert_eq!(type_of(&found, "umd"), "\"umd\"");
    assert!(!given.iter().any(|f| f == "*" || f == UNUSED), "{given:?}");
}

#[test]
fn a_member_of_global_this_is_looked_up_without_the_list_of_all() {
    let (found, given) = check(
        "const reached = globalThis.reachable; const location = window.reachable;
const own = window.document; type Empty = typeof globalThis extends () => void ? 1 : 2;
const called: Empty = null!; const either = (null! as typeof globalThis | undefined)?.reachable;",
    );
    assert_eq!((type_of(&found, "reached"), type_of(&found, "location")), ("5", "5"));
    assert_eq!(type_of(&found, "own"), "Document");
    assert_eq!(type_of(&found, "called"), "2");
    assert!(!given.iter().any(|f| f == "*" || f == UNUSED), "{given:?}");
}

#[test]
fn a_list_of_the_globals_merges_all() {
    let (found, given) = check(
        "type Has<K> = K extends keyof typeof globalThis ? 1 : 2;
const has: Has<'reachable'> = null!; const block: Has<'scoped'> = null!; const none: Has<'nowhere'> = null!;",
    );
    assert_eq!(type_of(&found, "has"), "1");
    // A block-scoped global is no property of globalThis.
    assert_eq!((type_of(&found, "block"), type_of(&found, "none")), ("2", "2"));
    assert!(given.iter().any(|f| f == "*"));
}

#[test]
fn a_global_named_through_global_this_is_merged_and_the_list_made_after_it_is_whole() {
    let (found, given) = check(
        "const status = (null! as globalThis.ResponseInit).status; const which = (null! as globalThis.Ordered).which();
const space: typeof globalThis.Space.b = null!;",
    );
    assert_eq!(type_of(&found, "status"), "number | undefined");
    assert_eq!((type_of(&found, "which"), type_of(&found, "space")), ("\"scoped\"", "2"));
    assert!(!given.iter().any(|f| f == "*" || f == UNUSED), "{given:?}");

    let (found, given) = check(
        "type Has<K> = K extends keyof typeof globalThis ? 1 : 2;
const named = (null! as globalThis.Both).a; const has: Has<'reachable'> = null!;
const own = window.document; const reached = globalThis.reachable; const last: globalThis.Inner = null!;",
    );
    assert_eq!((type_of(&found, "named"), type_of(&found, "has")), ("7", "1"));
    assert_eq!((type_of(&found, "own"), type_of(&found, "reached")), ("Document", "5"));
    assert_eq!(type_of(&found, "last"), "Inner");
    assert!(given.iter().any(|f| f == "*"));
}

/// Types that only the place of their declarations orders: the names of their symbols are the same.
#[test]
fn types_of_files_an_import_leads_to_are_in_the_order_of_the_program() {
    let first = "import './deep/last'; export function run(first: string): void {}
export const object = { first: 1 }; export const arrow = (first: string) => {};";
    let second = "export function run(second: string): void {}
export const object = { second: 1 }; export const arrow = (second: string) => {};";
    let third = "export const object = { third: 1 }; export const arrow = (third: string) => {};";
    let (found, _) = check_with(
        "import * as z from './z'; import * as a from './a'; import * as last from './deep/last'; import * as umd from 'umd';
declare const flag: boolean; declare const which: 1 | 2 | 3;
const functions = flag ? a.run : z.run; const turned = flag ? z.run : a.run;
const objects = flag ? a.object : z.object; const arrows = flag ? a.arrow : z.arrow;
const three = which === 1 ? a.object : which === 2 ? z.object : last.object;
const kept = which === 1 ? a.arrow : which === 2 ? z.arrow : last.arrow;
const list = [a.object, z.object, last.object];
const own = flag ? a.object : { own: 1 }; const packaged = flag ? a.arrow : umd.arrow;
const local = flag ? a.arrow : (local: string) => {};",
        &[
            ("/z.ts", first),
            ("/a.ts", second),
            ("/deep/last.ts", third),
        ],
    );
    // As tsc 7.1.2 has them: `last` is imported by `z` and comes first, `main` last.
    let expected = [
        ("functions", "(first: string) => void"),
        ("turned", "(first: string) => void"),
        ("objects", "{ first: number; } | { second: number; }"),
        ("arrows", "(first: string) => void"),
        ("three", "{ third: number; } | { first: number; } | { second: number; }"),
        ("kept", "(third: string) => void"),
        ("list", "({ third: number; } | { first: number; } | { second: number; })[]"),
        ("own", "{ second: number; } | { own: number; }"),
        ("packaged", "(second: string) => void"),
        ("local", "(second: string) => void"),
    ];
    for (name, spelled) in expected {
        assert_eq!(type_of(&found, name), spelled, "{name}");
    }
}
