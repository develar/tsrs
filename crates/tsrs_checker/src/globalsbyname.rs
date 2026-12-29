// Added in the fork github.com/develar/tsrs, 2026-12-29: globals merged by name (`Program::deferred_globals`).
//! Not in Go: globals merged by name. `initialize_checker` merges the globals of all files of the program before the
//! first type is made. A program that answers a few questions and exits may know which file declares which name without
//! parsing it (`DeferredGlobals`); the checker then merges a global when it is looked up first, from the files that
//! declare it, in the program's order, so its symbol is the one the merge of all files makes. Without
//! `Program::deferred_globals` none of this runs.

use rustc_hash::{FxHashMap, FxHashSet};
use tsrs_ast::{self as ast, HashedName, SourceFile, Symbol, SymbolTable};

use crate::*;

/// The files of a program that are not in `Program::source_files`, because no global of theirs was looked up.
pub trait DeferredGlobals: Send + Sync {
    /// The bound files among them that declare or augment global `name`, each with its index in the program's order of
    /// all files. An ambient module's name is in its quotes (`"fs"`), as its symbol's is.
    fn declaring(&self, name: &str) -> Vec<(usize, P<SourceFile>)>;

    /// All of them: something lists the globals (`typeof globalThis`, the symbols in scope).
    fn all(&self) -> Vec<(usize, P<SourceFile>)>;

    /// The index of `file` in the same order, deferred or not; None for a file whose globals are none of the program.
    fn index_of(&self, file: P<SourceFile>) -> Option<usize>;
}

/// What a checker merged so far.
pub(crate) struct GlobalsByName {
    program: &'static dyn DeferredGlobals,
    /// `Program::source_files` with their indexes.
    read: Vec<(usize, P<SourceFile>)>,
    merged: FxHashSet<Box<str>>,
    /// The tables of `declare global` blocks (address): a name found there is a global as well, looked up from inside.
    blocks: FxHashSet<usize>,
    noted: FxHashSet<usize>,
    all: bool,
}

/// The global symbols `file` declares itself, in the order `initialize_checker` merges them.
fn own_globals(file: P<SourceFile>) -> Option<P<SymbolTable>> {
    file.locals().filter(|_| !ast::is_external_or_common_js_module(file))
}

/// The `declare global` blocks of `file`, one for each symbol: it holds the declarations of all of them.
fn global_blocks(file: P<SourceFile>) -> impl Iterator<Item = (P<Node>, P<Symbol>)> {
    file.module_augmentations().iter().filter_map(|name| {
        let node = name.parent()?;
        let symbol = node.symbol()?;
        (ast::is_global_scope_augmentation(node) && symbol.declarations()[0] == node)
            .then_some((node, symbol))
    })
}

/// Whether global `symbol` is a property of `globalThis`: it is not block-scoped and no ambient module.
pub(crate) fn is_member_of_global_this(symbol: P<Symbol>) -> bool {
    !(symbol.flags().intersects(SymbolFlags::BlockScoped)
        || symbol.flags().intersects(SymbolFlags::ValueModule)
            && !symbol.declarations().is_empty()
            && symbol.declarations().iter().all(|d| ast::is_ambient_module(*d)))
}

impl GlobalsByName {
    pub(crate) fn new(
        program: &'static dyn DeferredGlobals,
        files: &[P<SourceFile>],
    ) -> Box<GlobalsByName> {
        let read = files.iter().filter_map(|&file| Some((program.index_of(file)?, file))).collect();
        Box::new(GlobalsByName {
            program,
            read,
            merged: FxHashSet::default(),
            blocks: FxHashSet::default(),
            noted: FxHashSet::default(),
            all: false,
        })
    }

    pub(crate) fn file_index_map(&self) -> FxHashMap<P<SourceFile>, usize> {
        self.read.iter().map(|&(index, file)| (file, index)).collect()
    }
}

impl Checker {
    /// Reads the tables of `file`'s `declare global` blocks, where its names are looked up first.
    fn note_deferred_file(&mut self, index: usize, file: P<SourceFile>) {
        let Some(state) = &mut self.globals_by_name else { return };
        if !state.noted.insert(file.addr()) {
            return;
        }
        for &name in file.module_augmentations() {
            if let Some(node) = name.parent().filter(|&n| ast::is_global_scope_augmentation(n)) {
                state.blocks.extend(node.locals().map(|t| t.addr()));
                state.blocks.extend(node.symbol().and_then(|s| s.exports()).map(|t| t.addr()));
            }
        }
        self.file_index_map.insert(file, index);
    }

    /// Before the first lookup of a global.
    pub(crate) fn begin_globals_by_name(&mut self) {
        let read = self.globals_by_name.as_ref().map_or_else(Vec::new, |s| s.read.clone());
        for (index, file) in read {
            self.note_deferred_file(index, file);
        }
    }

    /// Merges global `name` when `symbols` is a table of globals and nothing looked the name up before.
    #[inline]
    pub(crate) fn merge_global_for_lookup(&mut self, symbols: Option<P<SymbolTable>>, name: &str) {
        if self.globals_by_name.is_some() {
            self.merge_global_for_lookup_worker(symbols, name);
        }
    }

    #[cold]
    #[inline(never)]
    fn merge_global_for_lookup_worker(&mut self, symbols: Option<P<SymbolTable>>, name: &str) {
        let Some(symbols) = symbols else { return };
        let state = self.globals_by_name.as_ref().expect("asked where it is set");
        if symbols == self.globals || state.blocks.contains(&symbols.addr()) {
            self.merge_global_named(name);
        }
    }

    /// The part of `initialize_checker` that merges the files' globals, for `name` alone.
    pub(crate) fn merge_global_named(&mut self, name: &str) {
        let Some(state) = &mut self.globals_by_name else { return };
        if state.merged.contains(name) {
            return;
        }
        state.merged.insert(name.into());
        let mut files = if state.all {
            state.read.clone()
        } else {
            let mut files = state.program.declaring(name);
            files.extend(state.read.iter().copied());
            files
        };
        files.sort_unstable_by_key(|&(index, _)| index);
        files.dedup_by_key(|&mut (index, _)| index);
        let key = HashedName::new(name);
        for &(index, file) in &files {
            self.note_deferred_file(index, file);
            if let Some(symbol) = own_globals(file).and_then(|t| t.lookup_hashed(key)) {
                self.merge_global_symbol(symbol);
            }
            if file.symbol().is_some()
                && let Some((name, symbol)) =
                    file.global_exports().and_then(|t| t.lookup_entry(name))
                && !self.globals.has(name)
            {
                self.globals.set(name, symbol);
            }
        }
        for &(_, file) in &files {
            for (node, block) in global_blocks(file) {
                if let Some(symbol) = block.exports().and_then(|t| t.lookup_hashed(key)) {
                    self.merge_global_symbol(symbol);
                    // A declaration of a block in an ambient module sees all that any file declares in that module, and
                    // no lookup of the module led here.
                    let around = ast::find_ancestor(node.parent(), ast::is_ambient_module);
                    if let Some(module) = around.and_then(|m| m.symbol()) {
                        self.merge_global_named(module.name());
                    }
                }
            }
        }
    }

    /// Merges the globals `file` declares: a question is asked of a declaration itself, which no lookup led to. Nothing
    /// for a file whose globals are merged from the start, or are none of the program.
    pub fn merge_globals_of_file(&mut self, file: P<SourceFile>) {
        let Some(state) = &self.globals_by_name else { return };
        let Some(index) = state.program.index_of(file) else { return };
        self.note_deferred_file(index, file);
        let mut names = own_globals(file).map_or_else(Vec::new, |t| t.keys());
        names.extend(global_blocks(file).filter_map(|(_, s)| s.exports()).flat_map(|t| t.keys()));
        for name in names {
            self.merge_global_named(name);
        }
    }

    /// The exports of `symbol` where it is `globalThis`: the table of globals itself, in which a lookup merges the name.
    /// The copy that a module gets would lack each global merged after it.
    pub(crate) fn exports_of_global_this(&self, symbol: P<Symbol>) -> Option<P<SymbolTable>> {
        (self.globals_by_name.is_some() && symbol == self.global_this_symbol)
            .then_some(self.globals)
    }

    /// Before the exports of `symbol` are listed: those of `globalThis` are all globals.
    pub(crate) fn merge_all_globals_to_list(&mut self, symbol: P<Symbol>) {
        if symbol == self.global_this_symbol {
            self.merge_all_globals();
        }
    }

    /// Whether `t` is `typeof globalThis` and not all globals are merged. It has no signature and no index signature.
    pub(crate) fn is_unlisted_global_this(&self, t: P<Type>) -> bool {
        self.globals_by_name.as_ref().is_some_and(|s| !s.all)
            && t.symbol() == Some(self.global_this_symbol)
    }

    /// Member `name` of `typeof globalThis`, without the list of its members. None where that has to be made.
    pub(crate) fn get_member_of_global_this(
        &mut self,
        t: P<Type>,
        name: &str,
    ) -> Option<Option<P<Symbol>>> {
        if !self.is_unlisted_global_this(t) {
            return None;
        }
        self.merge_global_named(name);
        let found = self.globals.lookup(name).filter(|&s| is_member_of_global_this(s));
        Some(found.filter(|&s| self.symbol_is_value(s)))
    }

    /// Merges all globals: something lists them.
    pub(crate) fn merge_all_globals(&mut self) {
        let Some(state) = &mut self.globals_by_name else { return };
        if std::mem::replace(&mut state.all, true) {
            return;
        }
        state.read.extend(state.program.all());
        state.read.sort_unstable_by_key(|&(index, _)| index);
        state.read.dedup_by_key(|&mut (index, _)| index);
        for (index, file) in state.read.clone() {
            self.note_deferred_file(index, file);
            for name in file.global_exports().map_or_else(Vec::new, |t| t.keys()) {
                self.merge_global_named(name);
            }
            self.merge_globals_of_file(file);
        }
    }
}
