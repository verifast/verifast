//! Checks that each ghost command tag ends up, after macro expansion, where the source text of its ghost command says.
//!
//! The preprocessor writes `crate::VeriFast_ghost_command();` in front of each ghost command in a fn body (and, for a
//! block of ghost declarations, in front of the block's `}`), and records where. The translator runs each ghost command
//! at the call of `VeriFast_ghost_command` on the ghost command's line. That is right only if each tag statement of the
//! compiled crate is the preprocessor's, is a statement of its own in a fn body, and sits in the block that holds the
//! ghost command in the text, in source order.
//!
//! SOUNDNESS: tag_free_expansion checks that the tags change no other code. This check makes sure that the ghost steps run
//! where the user wrote them, and that a ghost command outside macro definitions is neither dropped nor copied:
//! - every use of `VeriFast_ghost_command` is the callee of a tag statement `crate::VeriFast_ghost_command();` whose tokens
//!   are the preprocessor's (written at a recorded tag position), with no attribute, in a fn or closure body;
//! - the tag statement is a statement of the block whose braces are, in the text, the innermost group around the tag (not
//!   counting the `$( .. )` of a repetition), with the same syntax context as the tag, so both come from the same tokens.
//!   Or, for a tag at the top of the body of a rule of a macro, the macro is used as a statement and the tag is a
//!   statement of the block that holds the call. In both cases, the statements of that block that come from the same
//!   tokens are in source order around the tag;
//! - a ghost command that is not in a macro definition has exactly one tag statement (the ranges in code that `#[cfg]`
//!   removes are dropped before, see cfg_removed). A ghost command in a macro definition has one per expansion of the
//!   rule (and repetition) that holds it, which can be none.

use crate::preprocessor::GhostRange;
use rustc_hir as hir;
use rustc_middle::ty::TyCtxt;
use rustc_span::{BytePos, Span};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const TAG: &str = "crate::VeriFast_ghost_command();";
const TAG_LEN: u32 = TAG.len() as u32;

/// A delimited group of a source file, with absolute positions.
struct Group {
    open: BytePos,
    /// The position after the closing delimiter.
    close_end: BytePos,
    parent: Option<usize>,
    /// The token before the open delimiter is `=>`.
    after_fat_arrow: bool,
    /// The group is (part of) the definition of a macro written in the text: `macro_rules! NAME ..` or `macro NAME ..`.
    macro_definition: bool,
    /// `$( .. )` in a macro definition.
    repetition: bool,
}

/// Where a tag is in the text.
struct Site {
    file: usize,
    /// The innermost group around the tag that is not a repetition.
    group: Option<usize>,
    in_macro_definition: bool,
    range: usize,
}

/// The groups of a file's text (as rustc has it), and the sites of the tags at the given positions.
fn scan(file: &rustc_span::SourceFile, file_index: usize, tags: &[(u32, usize)], sites: &mut HashMap<BytePos, Site>) -> Vec<Group> {
    use rustc_lexer::TokenKind;
    let mut groups: Vec<Group> = Vec::new();
    let Some(text) = file.src.as_ref() else { return groups };
    let text: &str = text;
    let tag_at: HashMap<u32, usize> = tags.iter().copied().collect();
    let abs = |offset: usize| file.start_pos + BytePos(offset as u32);
    let mut stack: Vec<usize> = Vec::new();
    // The last three tokens (not counting whitespace and comments), whether each is an identifier, and where each ends.
    let mut last: [&str; 3] = ["", "", ""];
    let mut last_is_ident = [false; 3];
    let mut last_end = [0usize; 3];
    // A `macro NAME (..)` whose `{ .. }` body may follow.
    let mut decl_macro_body_next = false;
    let mut pos = rustc_lexer::strip_shebang(text).unwrap_or(0);
    for token in rustc_lexer::tokenize(&text[pos..], rustc_lexer::FrontmatterAllowed::No) {
        let start = pos;
        pos += token.len as usize;
        let tok = &text[start..pos];
        match token.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => continue,
            _ => {}
        }
        if let Some(range) = tag_at.get(&(start as u32)).filter(|_| text[start..].starts_with(TAG)) {
            let group = stack.iter().rev().copied().find(|g| !groups[*g].repetition);
            let in_macro_definition = stack.iter().any(|g| groups[*g].macro_definition);
            sites.insert(abs(start), Site { file: file_index, group, in_macro_definition, range: *range });
        }
        let was_decl_macro_body_next = std::mem::replace(&mut decl_macro_body_next, false);
        match tok {
            "(" | "[" | "{" => {
                let inside_definition = stack.iter().any(|g| groups[*g].macro_definition);
                let macro_definition = (last[0] == "macro_rules" && last[1] == "!" && last_is_ident[2])
                    || (last[1] == "macro" && last_is_ident[2])
                    || (was_decl_macro_body_next && tok == "{");
                groups.push(Group {
                    open: abs(start),
                    close_end: abs(text.len()),
                    parent: stack.last().copied(),
                    after_fat_arrow: last[1] == "=" && last[2] == ">" && last_end[1] + 1 == last_end[2],
                    macro_definition,
                    repetition: inside_definition && tok == "(" && last[2] == "$",
                });
                stack.push(groups.len() - 1);
            }
            ")" | "]" | "}" => {
                if let Some(g) = stack.pop() {
                    groups[g].close_end = abs(pos);
                    // `macro NAME (..) { .. }`: the body follows the matcher.
                    decl_macro_body_next = tok == ")" && groups[g].macro_definition && !groups[g].repetition;
                }
            }
            _ => {}
        }
        last = [last[1], last[2], tok];
        last_is_ident = [last_is_ident[1], last_is_ident[2], token.kind == TokenKind::Ident];
        last_end = [last_end[1], last_end[2], pos];
    }
    groups
}

/// The callee of the statement if it is a call, with no arguments, of the crate's `VeriFast_ghost_command`.
fn tag_callee<'tcx>(tcx: TyCtxt<'tcx>, stmt: &'tcx hir::Stmt<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
    let hir::StmtKind::Semi(expr) = stmt.kind else { return None };
    let hir::ExprKind::Call(callee, []) = expr.kind else { return None };
    is_tag_fn(tcx, callee).then_some(callee)
}

/// Whether the expression is a path to the crate's `VeriFast_ghost_command`.
fn is_tag_fn<'tcx>(tcx: TyCtxt<'tcx>, expr: &'tcx hir::Expr<'tcx>) -> bool {
    let hir::ExprKind::Path(hir::QPath::Resolved(None, path)) = expr.kind else { return false };
    let hir::def::Res::Def(hir::def::DefKind::Fn, def_id) = path.res else { return false };
    def_id.is_local() && tcx.item_name(def_id).as_str() == "VeriFast_ghost_command"
}

struct TagStatements<'tcx> {
    tcx: TyCtxt<'tcx>,
    callees: HashSet<hir::HirId>,
    /// Each tag statement, with its block and its index in it.
    found: Vec<(&'tcx hir::Stmt<'tcx>, &'tcx hir::Block<'tcx>, usize)>,
    /// The other uses of `VeriFast_ghost_command`.
    stray: Vec<Span>,
}

impl<'tcx> hir::intravisit::Visitor<'tcx> for TagStatements<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }
    fn visit_block(&mut self, block: &'tcx hir::Block<'tcx>) {
        for (index, stmt) in block.stmts.iter().enumerate() {
            if let Some(callee) = tag_callee(self.tcx, stmt) {
                self.callees.insert(callee.hir_id);
                self.found.push((stmt, block, index));
            }
        }
        hir::intravisit::walk_block(self, block);
    }
    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        if is_tag_fn(self.tcx, expr) && !self.callees.contains(&expr.hir_id) {
            self.stray.push(expr.span);
        }
        hir::intravisit::walk_expr(self, expr);
    }
}

const FORGED: &str = "This is not the tag of a ghost command: only VeriFast may write `crate::VeriFast_ghost_command();`";
const STRAY: &str = "A ghost command tag must be a statement of its own (here, a macro or the code around it makes it part of an expression)";
const NOT_IN_FN: &str = "Ghost commands are not supported in a const or static initializer, an inline `const { .. }` block or an array length: VeriFast does not verify that code as part of the function";
const MOVED: &str = "This ghost command is not compiled where its text says: it is not a statement of the block that holds it in the text (a macro moved it)";
const OUT_OF_ORDER: &str = "This ghost command is not compiled where its text says: the statements around it are not in source order (a macro moved it)";
const DROPPED: &str = "This ghost command is not compiled (a macro or an attribute drops it), so VeriFast would not run it";
const COPIED: &str = "This ghost command is compiled more than once (a macro copies it)";

/// Checks the tags of the given ghost ranges (those that are not in code that `#[cfg]` removes) against the HIR.
pub fn check_ghost_tags<'tcx>(tcx: TyCtxt<'tcx>, ghost_ranges: &[Box<GhostRange>]) {
    let sm = tcx.sess.source_map();
    // The tags, by file: (position in the file, index of the range).
    let mut files: Vec<(Arc<rustc_span::SourceFile>, Vec<(u32, usize)>)> = Vec::new();
    for (index, gr) in ghost_ranges.iter().enumerate() {
        let Some(span) = gr.span() else { continue };
        let file_start = span.lo() - BytePos(gr.start_pos().byte_pos);
        for tag in [gr.tag, gr.block_end_tag].into_iter().flatten() {
            let file = sm.lookup_source_file(file_start + BytePos(tag));
            let at = match files.iter().position(|(f, _)| Arc::ptr_eq(f, &file)) {
                Some(at) => at,
                None => {
                    files.push((file, Vec::new()));
                    files.len() - 1
                }
            };
            files[at].1.push((tag, index));
        }
    }
    if files.is_empty() {
        return;
    }
    let mut sites = HashMap::new();
    let groups: Vec<Vec<Group>> =
        files.iter().enumerate().map(|(index, (file, tags))| scan(file, index, tags, &mut sites)).collect();

    let mut visitor = TagStatements { tcx, callees: HashSet::new(), found: Vec::new(), stray: Vec::new() };
    tcx.hir_walk_toplevel_module(&mut visitor);
    for span in &visitor.stray {
        tcx.dcx().struct_span_err(*span, STRAY).emit();
    }

    let mut counts: HashMap<BytePos, usize> = HashMap::new();
    for (stmt, block, index) in &visitor.found {
        let s = stmt.span.data();
        let Some(site) = sites.get(&s.lo).filter(|_| s.hi == s.lo + BytePos(TAG_LEN)) else {
            tcx.dcx().struct_span_err(stmt.span, FORGED).emit();
            continue;
        };
        *counts.entry(s.lo).or_insert(0) += 1;
        let hir::StmtKind::Semi(expr) = stmt.kind else { unreachable!() };
        if !tcx.hir_attrs(stmt.hir_id).is_empty() || !tcx.hir_attrs(expr.hir_id).is_empty() {
            tcx.dcx().struct_span_err(stmt.span, crate::cfg_removed::ATTRIBUTE_ON_GHOST_TAG).emit();
            continue;
        }
        let owner = tcx.hir_enclosing_body_owner(stmt.hir_id);
        if !matches!(tcx.hir_body_owner_kind(owner), hir::BodyOwnerKind::Fn | hir::BodyOwnerKind::Closure) {
            tcx.dcx().struct_span_err(stmt.span, NOT_IN_FN).emit();
            continue;
        }
        let groups = &groups[site.file];
        let b = block.span.data();
        let in_block_of_text = site.group.is_some_and(|g| {
            let g = &groups[g];
            b.ctxt == s.ctxt && b.hi == g.close_end && b.lo <= g.open
        });
        let in_block_of_call = site.in_macro_definition && site.group.is_some_and(|g| is_rule_body_of_statement_macro(groups, g, s, b));
        if !in_block_of_text && !in_block_of_call {
            tcx.dcx().struct_span_err(stmt.span, MOVED).emit();
            continue;
        }
        // The statements of the block that come from the same tokens as the tag are in source order around it.
        let same_tokens = |span: Span| span.data().ctxt == s.ctxt;
        let before = block.stmts[..*index].iter().rev().map(|st| st.span).find(|sp| same_tokens(*sp));
        let after = block.stmts[*index + 1..].iter().map(|st| st.span).chain(block.expr.map(|e| e.span)).find(|sp| same_tokens(*sp));
        if before.is_some_and(|sp| sp.hi() > s.lo) || after.is_some_and(|sp| sp.lo() < s.hi) {
            tcx.dcx().struct_span_err(stmt.span, OUT_OF_ORDER).emit();
        }
    }

    // A ghost command outside macro definitions is compiled exactly once.
    let mut positions: Vec<(&BytePos, &Site)> = sites.iter().collect();
    positions.sort_by_key(|(pos, _)| **pos);
    for (pos, site) in positions {
        if site.in_macro_definition {
            continue;
        }
        let span = ghost_ranges[site.range].span().unwrap();
        match counts.get(pos).copied().unwrap_or(0) {
            1 => {}
            0 => {
                tcx.dcx().struct_span_err(span, DROPPED).emit();
            }
            _ => {
                tcx.dcx().struct_span_err(span, COPIED).emit();
            }
        }
    }
    // A tag where rustc's lexer starts no token is in a literal or a comment, so it is not code.
    for (file, tags) in &files {
        for (tag, range) in tags {
            if !sites.contains_key(&(file.start_pos + BytePos(*tag))) {
                tcx.dcx().struct_span_err(ghost_ranges[*range].span().unwrap(), DROPPED).emit();
            }
        }
    }
}

/// Whether group `g` is the body of a rule of the macro whose expansion wrote the tag `s`, and that macro is used as a
/// statement of block `b`: the tag is then a statement of the block that holds the call.
fn is_rule_body_of_statement_macro(groups: &[Group], g: usize, s: rustc_span::SpanData, b: rustc_span::SpanData) -> bool {
    use rustc_span::hygiene::{ExpnKind, MacroKind};
    let mut call_ctxt = s.ctxt;
    if call_ctxt.is_root() {
        return false;
    }
    let expn = call_ctxt.remove_mark();
    let data = expn.expn_data();
    if !matches!(data.kind, ExpnKind::Macro(MacroKind::Bang, _)) {
        return false;
    }
    let call_site = data.call_site.data();
    if call_site.ctxt != call_ctxt || b.ctxt != call_ctxt || !(b.lo <= call_site.lo && call_site.hi <= b.hi) {
        return false;
    }
    // The groups of the macro's definition item that are not inside another one of them: for `macro_rules! m { .. }`,
    // the rules; for `macro m(..) { .. }`, the matcher and the body.
    let def = data.def_site.data();
    let in_def = |group: &Group| def.lo <= group.open && group.close_end <= def.hi;
    let top: Vec<usize> = (0..groups.len())
        .filter(|i| in_def(&groups[*i]) && groups[*i].parent.is_none_or(|p| !in_def(&groups[p])))
        .collect();
    let Some(&body) = top.last() else { return false };
    (groups[g].parent == Some(body) && groups[g].after_fat_arrow) || (g == body && top.len() == 2)
}
