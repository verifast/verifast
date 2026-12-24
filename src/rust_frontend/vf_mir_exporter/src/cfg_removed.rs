//! The code that `#[cfg]` (or a `#[cfg_attr]` that gives a `#[cfg]`) removes from the crate, and the ghost ranges in it.
//!
//! The preprocessor collects the ghost ranges from the text of each file, before rustc's expansion removes the code whose
//! cfg is false. A ghost range in removed code then belongs to no compiled item: before, it went to whatever kept item's
//! span held it (an enclosing module, fn body, or the crate's ghost declarations), where it was read as something else, or
//! declared ghost items that do not exist in the compiled crate. Such ranges are dropped here, before anything else sees
//! them.
//!
//! SOUNDNESS: a range is dropped only if both
//! - rustc's own cfg evaluator (`StripUnconfigured::configure`, with the session's cfg and the crate's features) says that
//!   the node around it is removed, on the text that rustc parsed (re-parsed here; the spans are those of rustc's
//!   SourceMap), and
//! - no node of the compiled crate (HIR) lies in that node's region. If one does, VeriFast and rustc disagree on what is
//!   removed, and it is a fatal error.
//! So no contract, ghost command or ghost declaration of compiled code is dropped. Ranges in removed code inside macro
//! calls or macro definitions are not seen (their tokens are not parsed here); they are handled as before.

use rustc_ast as ast;
use rustc_ast::visit::{self, Visitor};
use rustc_ast::HasAttrs;
use rustc_hir as hir;
use rustc_middle::ty::TyCtxt;
use rustc_span::{BytePos, Span};
use std::sync::Arc;

/// A region of a source file that `#[cfg]` removes: from the first attribute of the removed node to its end.
#[derive(Clone, Copy, Debug)]
pub struct Removed {
    pub span: Span,
    /// Whether the node is a fn without a body (`fn g();` in a trait or an extern block). Its contract comes after its `;`,
    /// so the ghost ranges right after the region (whose preceding token is its last one) are also in it.
    pub is_bodyless_fn: bool,
}

impl Removed {
    /// Whether the ghost range at `span`, whose preceding token ends at `end_of_preceding_token`, is in this region.
    pub fn holds(&self, span: Span, end_of_preceding_token: Option<BytePos>) -> bool {
        self.span.contains(span) || (self.is_bodyless_fn && end_of_preceding_token == Some(self.span.hi()))
    }
}

/// Whether rustc's cfg evaluator keeps a node with these attributes (what expansion does with the node's `cfg` and
/// `cfg_attr` attributes, which it takes before any other attribute).
fn is_kept(strip: &rustc_expand::config::StripUnconfigured<'_>, attrs: &[ast::Attribute], span: Span) -> bool {
    if !attrs.iter().any(|attr| attr.has_name(rustc_span::sym::cfg) || attr.has_name(rustc_span::sym::cfg_attr)) {
        return true;
    }
    // `configure` takes the whole node; a match arm with only these attributes is the cheapest node that has them.
    let carrier = ast::Arm {
        attrs: attrs.iter().cloned().collect(),
        pat: Box::new(ast::Pat { id: ast::DUMMY_NODE_ID, kind: ast::PatKind::Wild, span }),
        guard: None,
        body: None,
        span,
        id: ast::DUMMY_NODE_ID,
        is_placeholder: false,
    };
    strip.configure(carrier).is_some()
}

/// The region of a node: from its first attribute to its end.
fn region(attrs: &[ast::Attribute], span: Span) -> Span {
    attrs.iter().fold(span, |region, attr| if attr.span.ctxt().is_root() { region.to(attr.span) } else { region })
}

struct RemovedVisitor<'a, 'b> {
    strip: &'a rustc_expand::config::StripUnconfigured<'a>,
    removed: &'b mut Vec<Removed>,
    refused: &'b mut Vec<Span>,
}

/// SOUNDNESS: the preprocessor tags a ghost command in a fn body with the statement `crate::VeriFast_ghost_command();`
/// where the ghost range is. Between an attribute and the code that it is for (`#[cfg(kani)] //@ assert true;` before
/// `return 0;`), the attribute is then that of the tag, not of the code: `#[cfg(kani)]` removes the tag, and rustc-verifast
/// compiles the `return 0;` that real rustc removes. So a tag with an attribute is refused.
pub(crate) const ATTRIBUTE_ON_GHOST_TAG: &str = "Ghost commands are not supported between an attribute and the code that it is for";

/// Whether `stmt` is the preprocessor's tag `crate::VeriFast_ghost_command();`.
pub(crate) fn is_ghost_command_tag(stmt: &ast::Stmt) -> bool {
    let (ast::StmtKind::Semi(expr) | ast::StmtKind::Expr(expr)) = &stmt.kind else { return false };
    let ast::ExprKind::Call(callee, args) = &expr.kind else { return false };
    let ast::ExprKind::Path(None, path) = &callee.kind else { return false };
    args.is_empty()
        && path.segments.len() == 2
        && path.segments[0].ident.name == rustc_span::symbol::kw::Crate
        && path.segments[1].ident.name.as_str() == "VeriFast_ghost_command"
}

impl<'a, 'b> RemovedVisitor<'a, 'b> {
    /// Whether the node is removed; if so, it is recorded (and not visited further).
    fn removes(&mut self, attrs: &[ast::Attribute], span: Span, is_bodyless_fn: bool) -> bool {
        if is_kept(self.strip, attrs, span) {
            return false;
        }
        self.removed.push(Removed { span: region(attrs, span), is_bodyless_fn });
        true
    }
}

fn is_bodyless_fn(f: &ast::Fn) -> bool {
    f.body.is_none()
}

impl<'ast, 'a, 'b> Visitor<'ast> for RemovedVisitor<'a, 'b> {
    fn visit_item(&mut self, item: &'ast ast::Item) {
        if !self.removes(&item.attrs, item.span, false) {
            visit::walk_item(self, item);
        }
    }
    fn visit_foreign_item(&mut self, item: &'ast ast::ForeignItem) {
        let bodyless = matches!(&item.kind, ast::ForeignItemKind::Fn(f) if is_bodyless_fn(f));
        if !self.removes(&item.attrs, item.span, bodyless) {
            visit::walk_item(self, item);
        }
    }
    fn visit_assoc_item(&mut self, item: &'ast ast::AssocItem, ctxt: visit::AssocCtxt) {
        let bodyless = matches!(&item.kind, ast::AssocItemKind::Fn(f) if is_bodyless_fn(f));
        if !self.removes(&item.attrs, item.span, bodyless) {
            visit::walk_assoc_item(self, item, ctxt);
        }
    }
    fn visit_stmt(&mut self, stmt: &'ast ast::Stmt) {
        if !stmt.attrs().is_empty() && is_ghost_command_tag(stmt) {
            self.refused.push(stmt.span);
        }
        if !self.removes(stmt.attrs(), stmt.span, false) {
            visit::walk_stmt(self, stmt);
        }
    }
    fn visit_expr(&mut self, expr: &'ast ast::Expr) {
        if !self.removes(&expr.attrs, expr.span, false) {
            visit::walk_expr(self, expr);
        }
    }
    fn visit_arm(&mut self, arm: &'ast ast::Arm) {
        if !self.removes(&arm.attrs, arm.span, false) {
            visit::walk_arm(self, arm);
        }
    }
    fn visit_field_def(&mut self, field: &'ast ast::FieldDef) {
        if !self.removes(&field.attrs, field.span, false) {
            visit::walk_field_def(self, field);
        }
    }
    fn visit_variant(&mut self, variant: &'ast ast::Variant) {
        if !self.removes(&variant.attrs, variant.span, false) {
            visit::walk_variant(self, variant);
        }
    }
    fn visit_param(&mut self, param: &'ast ast::Param) {
        if !self.removes(&param.attrs, param.span, false) {
            visit::walk_param(self, param);
        }
    }
    fn visit_generic_param(&mut self, param: &'ast ast::GenericParam) {
        let span = param.span();
        if !self.removes(&param.attrs, span, false) {
            visit::walk_generic_param(self, param);
        }
    }
    fn visit_expr_field(&mut self, field: &'ast ast::ExprField) {
        if !self.removes(&field.attrs, field.span, false) {
            visit::walk_expr_field(self, field);
        }
    }
    fn visit_pat_field(&mut self, field: &'ast ast::PatField) {
        if !self.removes(&field.attrs, field.span, false) {
            visit::walk_pat_field(self, field);
        }
    }
}

/// The regions that `#[cfg]` removes from the given files (those that the preprocessor read, as rustc's SourceMap has
/// them), and the ghost command tags that have an attribute (see `ATTRIBUTE_ON_GHOST_TAG`). A file whose text does not
/// parse as a module (e.g. one that `include!` reads as an expression) gives none.
pub fn removed_regions<'tcx>(
    tcx: TyCtxt<'tcx>,
    files: &[Arc<rustc_span::SourceFile>],
    refused: &mut Vec<Span>,
) -> Vec<Removed> {
    let sess = tcx.sess;
    let strip = rustc_expand::config::StripUnconfigured {
        sess,
        features: Some(tcx.features()),
        config_tokens: false,
        lint_node_id: ast::CRATE_NODE_ID,
    };
    // Parsing again must not report anything: a separate ParseSess with a silent emitter, on rustc's SourceMap (so that the
    // spans are rustc's: a file of the same name is not added again).
    let dcx = rustc_errors::DiagCtxt::new(Box::new(rustc_errors::emitter::SilentEmitter));
    let psess = rustc_session::parse::ParseSess::with_dcx(dcx, sess.psess.clone_source_map());
    let mut removed = Vec::new();
    for file in files {
        let Some(src) = file.src.as_ref() else { continue };
        let parser = rustc_parse::new_parser_from_source_str(
            &psess,
            file.name.clone(),
            String::clone(src),
            rustc_parse::lexer::StripTokens::ShebangAndFrontmatter,
        );
        let mut parser = match parser {
            Ok(parser) => parser,
            Err(errors) => {
                errors.into_iter().for_each(|error| error.cancel());
                continue;
            }
        };
        let krate = match parser.parse_crate_mod() {
            Ok(krate) => krate,
            Err(error) => {
                error.cancel();
                continue;
            }
        };
        let whole_file = Span::with_root_ctxt(file.start_pos, file.end_position());
        if !krate.items.iter().all(|item| whole_file.contains(item.span)) {
            // Not rustc's file (the text was added as another file): its spans would not be rustc's.
            continue;
        }
        // A module file's inner attributes are the module's: `#![cfg(..)]` there removes the whole module.
        if !is_kept(&strip, &krate.attrs, whole_file) {
            removed.push(Removed { span: whole_file, is_bodyless_fn: false });
            continue;
        }
        let mut visitor = RemovedVisitor { strip: &strip, removed: &mut removed, refused: &mut *refused };
        for item in &krate.items {
            visitor.visit_item(item);
        }
    }
    removed
}

/// The spans of the nodes of the compiled crate (at their call site if they come from a macro).
struct HirSpans<'tcx> {
    tcx: TyCtxt<'tcx>,
    spans: Vec<Span>,
}

impl<'tcx> HirSpans<'tcx> {
    fn add(&mut self, span: Span) {
        let span = span.source_callsite();
        if !span.is_dummy() {
            self.spans.push(span);
        }
    }
}

impl<'tcx> hir::intravisit::Visitor<'tcx> for HirSpans<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }
    fn visit_item(&mut self, i: &'tcx hir::Item<'tcx>) {
        self.add(i.span);
        hir::intravisit::walk_item(self, i);
    }
    fn visit_trait_item(&mut self, i: &'tcx hir::TraitItem<'tcx>) {
        self.add(i.span);
        hir::intravisit::walk_trait_item(self, i);
    }
    fn visit_impl_item(&mut self, i: &'tcx hir::ImplItem<'tcx>) {
        self.add(i.span);
        hir::intravisit::walk_impl_item(self, i);
    }
    fn visit_foreign_item(&mut self, i: &'tcx hir::ForeignItem<'tcx>) {
        self.add(i.span);
        hir::intravisit::walk_foreign_item(self, i);
    }
    fn visit_stmt(&mut self, s: &'tcx hir::Stmt<'tcx>) {
        self.add(s.span);
        hir::intravisit::walk_stmt(self, s);
    }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.add(e.span);
        hir::intravisit::walk_expr(self, e);
    }
    fn visit_arm(&mut self, a: &'tcx hir::Arm<'tcx>) {
        self.add(a.span);
        hir::intravisit::walk_arm(self, a);
    }
    fn visit_param(&mut self, p: &'tcx hir::Param<'tcx>) {
        self.add(p.span);
        hir::intravisit::walk_param(self, p);
    }
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        self.add(p.span);
        hir::intravisit::walk_pat(self, p);
    }
    fn visit_field_def(&mut self, f: &'tcx hir::FieldDef<'tcx>) {
        self.add(f.span);
        hir::intravisit::walk_field_def(self, f);
    }
    fn visit_variant(&mut self, v: &'tcx hir::Variant<'tcx>) {
        self.add(v.span);
        hir::intravisit::walk_variant(self, v);
    }
    fn visit_generic_param(&mut self, p: &'tcx hir::GenericParam<'tcx>) {
        self.add(p.span);
        hir::intravisit::walk_generic_param(self, p);
    }
    fn visit_expr_field(&mut self, f: &'tcx hir::ExprField<'tcx>) {
        self.add(f.span);
        hir::intravisit::walk_expr_field(self, f);
    }
    fn visit_pat_field(&mut self, f: &'tcx hir::PatField<'tcx>) {
        self.add(f.span);
        hir::intravisit::walk_pat_field(self, f);
    }
}

/// Drops the ghost ranges in removed code, after checking with the compiled crate that each region that holds one is
/// indeed removed: a node of the HIR that lies in the region, or that overlaps it without enclosing it, is a fatal error.
pub fn drop_removed_ghost_ranges<'tcx>(
    tcx: TyCtxt<'tcx>,
    files: &[Arc<rustc_span::SourceFile>],
    ghost_ranges: &mut Vec<Box<crate::preprocessor::GhostRange>>,
) {
    let mut refused = Vec::new();
    let removed = removed_regions(tcx, files, &mut refused);
    for span in &refused {
        tcx.dcx().struct_span_err(*span, ATTRIBUTE_ON_GHOST_TAG).emit();
    }
    tcx.dcx().abort_if_errors();
    let region_of = |span: Span, end_of_preceding_token: Option<BytePos>| {
        removed.iter().position(|r| r.holds(span, end_of_preceding_token))
    };
    let mut used: Vec<usize> = ghost_ranges
        .iter()
        .filter_map(|gr| gr.span().and_then(|span| region_of(span, end_of_preceding_token_pos(gr))))
        .collect();
    used.sort_unstable();
    used.dedup();
    if used.is_empty() {
        return;
    }
    let mut hir_spans = HirSpans { tcx, spans: Vec::new() };
    tcx.hir_walk_toplevel_module(&mut hir_spans);
    for index in &used {
        let region = removed[*index].span;
        // A node meets the region if it shares a position with it (an empty node: if it is strictly inside). That is
        // fine only for a node that encloses the region (and is larger).
        let kept = hir_spans.spans.iter().find(|span| {
            let meets = if span.is_empty() {
                region.lo() < span.lo() && span.lo() < region.hi()
            } else {
                span.lo() < region.hi() && region.lo() < span.hi()
            };
            let encloses = span.lo() <= region.lo() && region.hi() <= span.hi() && **span != region;
            meets && !encloses
        });
        if let Some(kept) = kept {
            tcx.dcx()
                .struct_span_fatal(
                    region,
                    "VeriFast and rustc disagree on whether `#[cfg]` removes this code (a compiled node is in it), so the ghost annotations in it cannot be dropped",
                )
                .with_span_note(*kept, "compiled node")
                .emit();
        }
    }
    let in_used = |span: Span, end_of_preceding_token: Option<BytePos>| {
        used.iter().any(|index| removed[*index].holds(span, end_of_preceding_token))
    };
    ghost_ranges.retain(|gr| !gr.span().is_some_and(|span| in_used(span, end_of_preceding_token_pos(gr))));
}

/// The position of the end of the token that precedes the ghost range, in the source map (`end_of_preceding_token` is
/// relative to the start of the source file). None for a dummy range.
fn end_of_preceding_token_pos(gr: &crate::preprocessor::GhostRange) -> Option<BytePos> {
    let span = gr.span()?;
    let source_file_start_pos = span.lo() - BytePos(gr.start_pos().byte_pos);
    Some(source_file_start_pos + BytePos(gr.end_of_preceding_token.byte_pos))
}
