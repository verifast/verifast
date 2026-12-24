//! Checks that the ghost command tags that the preprocessor writes into the text change nothing in the crate that rustc
//! expands, other than adding the tag statements themselves.
//!
//! The preprocessor writes `crate::VeriFast_ghost_command();` in front of each ghost command in a fn body, before macro
//! expansion and `#[cfg]` stripping. Macros, attributes and builtins see those tokens. A macro rule can match on them, a
//! `#[cfg(..)]` meant for the next statement can take the tag instead, `column!()` sees the tag's bytes, and so on. Then
//! the code that VeriFast verifies is not the code that rustc compiles. Rules about which tokens may stand next to a tag
//! cannot be complete in a macro body, where any token that decides what a group is can come from a metavariable.
//!
//! SOUNDNESS: so rustc expands the crate a second time, in a session of its own, from the same files without the tags (all
//! other preprocessing is kept). The two expanded crates must print the same once the tag statements are taken out (and
//! the tag tokens in the bodies of macro definitions, which are not code: what they produce is compared where they are
//! expanded). Each identifier is printed with the marks of its syntax context and the macro of each mark, so that two
//! identifiers that print the same but resolve differently (one written by a macro, one passed to it, or two written by
//! different macros) differ. A tag that is not a statement of its
//! own, or that has an attribute, is not taken out, so it makes the crates differ.
//!
//! Two differences are not real ones, so they are normalized away in both crates:
//! - A block-like expression statement `e` (`if .. { .. }`, a loop, a block) right before a ghost command is followed by
//!   the tag in one crate and not in the other. If it ends a block or the output of a statement macro (`m!(..);`), it is
//!   then the tail, or takes the call's `;`, in one crate and not in the other. In the crate with the tags it is a
//!   statement followed by another one, so rustc requires its type to be `()`, and then `e` and `e;` do the same thing.
//!   So such a statement (one whose expression ends where, in the text, a ghost command's tag follows) is printed as
//!   `e;` in both. This is lenient: where the tag does not end up as a statement after `e` (a macro dropped it), `e` can
//!   be a tail of another type in one crate. tag_free_bodies compares the types, so it refuses that case.
//! - Whether the `;` of a statement macro stays as an empty statement depends on the last statement of its output, which
//!   can be a tag. Empty statements are left out. One does nothing. One after a block-like `e` at the end of a block makes
//!   `e` a statement, which rustc requires to have type `()`, so leaving it out does not change what the block does.
//!
//! Spans are not compared here: they matter for `line!()`, `column!()` and `file!()`, which are expanded to literals
//! before printing, for `Location::caller()` in code that rustc evaluates at compile time, which tag_free_bodies checks,
//! and otherwise only for diagnostics and panic locations.
//!
//! Equal text does not mean equal code: a name can resolve differently, and the normalization of a block-like statement
//! before a tag is right only for an expression of type `()`. tag_free_bodies compares what rustc decides after name
//! resolution and type checking. This check comes first because its messages point at the expansion that differs.

use rustc_ast as ast;
use rustc_ast::mut_visit::{self, MutVisitor};
use rustc_ast::tokenstream::{TokenStream, TokenTree};
use rustc_ast_pretty::pprust::state::{AnnNode, PpAnn, State};
use rustc_middle::ty::TyCtxt;
use rustc_span::{BytePos, Span};
use std::collections::HashSet;
use std::path::Path;

/// An item of the expanded crate as printed, with the items of a module as children (they are not in `text`).
pub struct Printed {
    /// Where the item is, in the session that printed it.
    span: Span,
    text: String,
    children: Vec<Printed>,
}

/// Whether the statement is the preprocessor's tag, with no attribute.
fn is_plain_tag(stmt: &ast::Stmt) -> bool {
    matches!(&stmt.kind, ast::StmtKind::Semi(expr) if expr.attrs.is_empty())
        && crate::cfg_removed::is_ghost_command_tag(stmt)
}

/// Whether the token trees at the start of `trees` are those of the tag.
fn starts_with_tag(trees: &[TokenTree]) -> bool {
    use rustc_ast::token::{Delimiter, TokenKind};
    let [TokenTree::Token(t0, _), TokenTree::Token(t1, _), TokenTree::Token(t2, _), TokenTree::Delimited(_, _, delim, args), TokenTree::Token(t3, _), ..] =
        trees
    else {
        return false;
    };
    matches!(t0.kind, TokenKind::Ident(name, _) if name == rustc_span::symbol::kw::Crate)
        && t1.kind == TokenKind::PathSep
        && matches!(t2.kind, TokenKind::Ident(name, _) if name.as_str() == "VeriFast_ghost_command")
        && *delim == Delimiter::Parenthesis
        && args.is_empty()
        && t3.kind == TokenKind::Semi
}

/// The token stream without the tags in it, at any depth.
fn without_tags(tokens: &TokenStream) -> TokenStream {
    let trees: Vec<TokenTree> = tokens.iter().cloned().collect();
    let mut out = Vec::with_capacity(trees.len());
    let mut i = 0;
    while i < trees.len() {
        if starts_with_tag(&trees[i..]) {
            i += 5;
            continue;
        }
        out.push(match &trees[i] {
            TokenTree::Delimited(dspan, spacing, delim, inner) => {
                TokenTree::Delimited(*dspan, *spacing, *delim, without_tags(inner))
            }
            tree => tree.clone(),
        });
        i += 1;
    }
    TokenStream::new(out)
}

/// Takes the tag statements out of blocks, and the tag tokens out of macro definitions. A block-like expression
/// statement whose expression ends at one of `ends_before_tags` (see the module comment) becomes `e;`.
struct Normalizer {
    ends_before_tags: HashSet<BytePos>,
}

impl MutVisitor for Normalizer {
    fn visit_block(&mut self, block: &mut ast::Block) {
        // Whether the `;` of a statement macro `m!(..);` stays as an empty statement depends on the last statement of the
        // macro's output, which can be a tag. An empty statement does nothing (see the module comment for the tail).
        block.stmts.retain(|stmt| !is_plain_tag(stmt) && !matches!(stmt.kind, ast::StmtKind::Empty));
        for stmt in block.stmts.iter_mut() {
            let (ast::StmtKind::Expr(expr) | ast::StmtKind::Semi(expr)) = &stmt.kind else { continue };
            if rustc_ast::util::classify::expr_requires_semi_to_be_stmt(expr)
                || !self.ends_before_tags.contains(&expr.span.data().hi)
            {
                continue;
            }
            let kind = std::mem::replace(&mut stmt.kind, ast::StmtKind::Empty);
            let (ast::StmtKind::Expr(expr) | ast::StmtKind::Semi(expr)) = kind else { unreachable!() };
            stmt.kind = ast::StmtKind::Semi(expr);
        }
        mut_visit::walk_block(self, block);
    }
    fn visit_macro_def(&mut self, def: &mut ast::MacroDef) {
        def.body.tokens = without_tags(&def.body.tokens);
        mut_visit::walk_macro_def(self, def);
    }
}

/// Prints each identifier with the marks of its syntax context: the expansions (numbered in the order in which rustc
/// collects the macro calls, which is the same in both sessions as long as the calls are the same), their
/// transparencies, and the kind and definition of the macro of each expansion (two macros can write the same text, and
/// a name that they write resolves where the macro is defined).
struct Hygiene<'tcx> {
    tcx: TyCtxt<'tcx>,
}

impl<'tcx> PpAnn for Hygiene<'tcx> {
    fn post(&self, state: &mut State<'_>, node: AnnNode<'_>) {
        if let AnnNode::Ident(ident) = node {
            let marks = ident.span.ctxt().marks();
            if !marks.is_empty() {
                let marks: Vec<String> = marks
                    .iter()
                    .map(|(expn, transparency)| {
                        let data = expn.expn_data();
                        let def = data.macro_def_id.map(|def_id| self.tcx.def_path_debug_str(def_id));
                        format!("{}:{:?}:{:?}:{:?}", expn.local_id.as_u32(), transparency, data.kind, def)
                    })
                    .collect();
                state.s.space();
                state.synth_comment(marks.join(","));
            }
        }
    }
}

fn print(tcx: TyCtxt<'_>, attrs: ast::AttrVec, items: Vec<Box<ast::Item>>) -> String {
    let krate = ast::Crate {
        id: ast::DUMMY_NODE_ID,
        attrs,
        items: items.into_iter().collect(),
        spans: ast::ModSpans::default(),
        is_placeholder: false,
    };
    rustc_ast_pretty::pprust::print_crate(
        tcx.sess.source_map(),
        &krate,
        rustc_span::FileName::Custom(String::new()),
        String::new(),
        &Hygiene { tcx },
        false,
        tcx.sess.edition(),
        &tcx.sess.psess.attr_id_generator,
    )
}

fn print_items(tcx: TyCtxt<'_>, items: Vec<Box<ast::Item>>) -> Vec<Printed> {
    items
        .into_iter()
        .map(|mut item| {
            let span = item.span;
            let mut children = Vec::new();
            if let ast::ItemKind::Mod(_, _, ast::ModKind::Loaded(sub, _, _)) = &mut item.kind {
                children = print_items(tcx, std::mem::take(sub).into_iter().collect());
            }
            Printed { span, text: print(tcx, ast::AttrVec::new(), vec![item]), children }
        })
        .collect()
}

/// The positions where the last token (that is not a tag) before each tag ends, in each file. `tags` gives, for each file
/// that the preprocessor read, the positions of the tags (with tags) or where they would be (without tags).
fn ends_before_tags(tcx: TyCtxt<'_>, tags: &[(Box<Path>, Vec<u32>)]) -> HashSet<BytePos> {
    use rustc_lexer::TokenKind;
    const TAG: &str = "crate::VeriFast_ghost_command();";
    let sm = tcx.sess.source_map();
    let mut ends = HashSet::new();
    for (path, positions) in tags {
        if positions.is_empty() {
            continue;
        }
        let filename = rustc_span::FileName::Real(sm.path_mapping().to_real_filename(sm.working_dir(), &**path));
        let Some(file) = sm.get_source_file(&filename) else { continue };
        let Some(text) = file.src.as_ref() else { continue };
        let text: &str = text;
        let mut positions = positions.clone();
        positions.sort_unstable();
        let mut next = positions.iter().peekable();
        let mut last_end = 0usize;
        let mut pos = rustc_lexer::strip_shebang(text).unwrap_or(0);
        let mut in_tag_until = 0usize;
        for token in rustc_lexer::tokenize(&text[pos..], rustc_lexer::FrontmatterAllowed::No) {
            let start = pos;
            pos += token.len as usize;
            while next.peek().is_some_and(|p| **p as usize <= start) {
                ends.insert(file.start_pos + BytePos(last_end as u32));
                next.next();
            }
            if start < in_tag_until {
                continue;
            }
            if text[start..].starts_with(TAG) && positions.binary_search(&(start as u32)).is_ok() {
                in_tag_until = start + TAG.len();
                continue;
            }
            if !matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
                last_end = pos;
            }
        }
        for _ in next {
            ends.insert(file.start_pos + BytePos(last_end as u32));
        }
    }
    ends
}

/// The expanded crate of the session, normalized and printed: first its inner attributes, then its items. `tags`: see
/// ends_before_tags.
pub fn print_expanded_crate(tcx: TyCtxt<'_>, tags: &[(Box<Path>, Vec<u32>)]) -> Vec<Printed> {
    let mut krate = tcx.resolver_for_lowering().1.borrow().clone();
    Normalizer { ends_before_tags: ends_before_tags(tcx, tags) }.visit_crate(&mut krate);
    let attrs = std::mem::take(&mut krate.attrs);
    let mut printed = vec![Printed { span: krate.spans.inner_span, text: print(tcx, attrs, Vec::new()), children: Vec::new() }];
    printed.extend(print_items(tcx, krate.items.into_iter().collect()));
    printed
}

/// Reads the files as the exporter does, but without the ghost command tags, and records where the tags would be.
struct TagFreeFileLoader {
    tags: std::sync::Arc<std::sync::Mutex<Vec<(Box<Path>, Vec<u32>)>>>,
}

impl rustc_span::source_map::FileLoader for TagFreeFileLoader {
    fn file_exists(&self, path: &std::path::Path) -> bool {
        path.exists()
    }
    fn read_file(&self, path: &std::path::Path) -> std::io::Result<String> {
        let contents = std::fs::read_to_string(path)?;
        // As in the exporter's own file loader.
        if path.to_string_lossy().contains("toolchains") {
            Ok(contents)
        } else {
            let (text, tags) = crate::preprocessor::preprocess_without_tags(&contents);
            self.tags.lock().unwrap().push((path.into(), tags));
            Ok(text)
        }
    }
    fn read_binary_file(&self, path: &std::path::Path) -> std::io::Result<std::sync::Arc<[u8]>> {
        Ok(std::sync::Arc::from(std::fs::read(path)?))
    }
    fn current_directory(&self) -> std::io::Result<std::path::PathBuf> {
        std::env::current_dir()
    }
}

struct ReferenceCalls {
    printed: Option<Vec<Printed>>,
    analysed: Option<crate::tag_free_bodies::Analysed>,
    tags: std::sync::Arc<std::sync::Mutex<Vec<(Box<Path>, Vec<u32>)>>>,
}

impl rustc_driver::Callbacks for ReferenceCalls {
    fn config(&mut self, config: &mut rustc_interface::Config) {
        config.file_loader = Some(Box::new(TagFreeFileLoader { tags: self.tags.clone() }));
        // The real session reports the diagnostics.
        config.psess_created = Some(Box::new(|psess| psess.dcx().make_silent()));
    }
    fn after_expansion<'tcx>(&mut self, _compiler: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> rustc_driver::Compilation {
        if tcx.dcx().has_errors().is_some() {
            return rustc_driver::Compilation::Stop;
        }
        let tags = std::mem::take(&mut *self.tags.lock().unwrap());
        self.printed = Some(print_expanded_crate(tcx, &tags));
        rustc_driver::Compilation::Continue
    }
    fn after_analysis<'tcx>(&mut self, _compiler: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> rustc_driver::Compilation {
        if tcx.dcx().has_errors().is_none() {
            self.analysed = Some(crate::tag_free_bodies::print_analysed_crate(tcx, false));
        }
        rustc_driver::Compilation::Stop
    }
}

/// Compiles the crate in a session of its own, with the same arguments, from the files without the tags, up to the end
/// of rustc's analysis. Returns the expanded crate (see print_expanded_crate) and what rustc decided about it (see
/// tag_free_bodies). Each is None if that session has errors by then.
pub fn reference_session(rustc_args: &[String]) -> (Option<Vec<Printed>>, Option<crate::tag_free_bodies::Analysed>) {
    let mut calls = ReferenceCalls { printed: None, analysed: None, tags: Default::default() };
    match rustc_driver::catch_fatal_errors(|| rustc_driver::run_compiler(rustc_args, &mut calls)) {
        Ok(()) => (calls.printed, calls.analysed),
        Err(_) => (calls.printed, None),
    }
}

/// The first item (at any depth) that differs, with the first line of each print that differs.
fn first_difference<'a>(tagged: &'a [Printed], reference: &'a [Printed]) -> Option<(Option<&'a Printed>, String, String)> {
    let first_line_that_differs = |a: &str, b: &str| {
        let (mut la, mut lb) = (a.lines(), b.lines());
        loop {
            match (la.next(), lb.next()) {
                (Some(x), Some(y)) if x == y => continue,
                (x, y) => return (x.unwrap_or("").trim().to_owned(), y.unwrap_or("").trim().to_owned()),
            }
        }
    };
    for i in 0..tagged.len().max(reference.len()) {
        match (tagged.get(i), reference.get(i)) {
            (Some(a), Some(b)) => {
                if a.text != b.text {
                    let (x, y) = first_line_that_differs(&a.text, &b.text);
                    return Some((Some(a), x, y));
                }
                if let Some((item, x, y)) = first_difference(&a.children, &b.children) {
                    return Some((item.or(Some(a)), x, y));
                }
            }
            (Some(a), None) => return Some((Some(a), first_line_that_differs(&a.text, "").0, String::new())),
            (None, Some(b)) => return Some((None, String::new(), first_line_that_differs("", &b.text).1)),
            (None, None) => unreachable!(),
        }
    }
    None
}

const TAGS_CHANGE_CODE: &str = "The ghost command tags change the code that rustc compiles here: with them, the crate expands differently than without them (a macro, an attribute or a builtin such as `column!` sees the tags, or a tag is not a statement of its own)";

/// Reports an error if the crate that the real session expanded (`tagged`) differs from the reference expansion.
pub fn check(tcx: TyCtxt<'_>, tagged: &[Printed], reference: &Option<Vec<Printed>>) {
    let Some(reference) = reference else {
        tcx.dcx().err("Without the ghost command tags, rustc does not expand this crate without errors, so VeriFast cannot check that the tags change nothing else");
        return;
    };
    if let Some((item, with, without)) = first_difference(tagged, reference) {
        let note = format!("first difference, with the tags: `{}`; without them: `{}`", with, without);
        match item {
            Some(item) => tcx.dcx().struct_span_err(item.span, TAGS_CHANGE_CODE).with_note(note).emit(),
            None => tcx.dcx().struct_err(TAGS_CHANGE_CODE).with_note(note).emit(),
        };
    }
}
