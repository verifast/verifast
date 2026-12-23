//! Which `Add`, `Sub` and `Mul` of an exported body are calls of `intrinsics::wrapping_add`, `wrapping_sub` and
//! `wrapping_mul` (for example std's `u32::wrapping_sub`, copied into a verified crate, is one such call).
//!
//! rustc's MIR pass LowerIntrinsics, which runs before the MIR that is exported is taken (`mir_drops_elaborated_and_const_checked`),
//! turns each call `dest = wrapping_add(a, b)` into an assignment `dest = Add(a, b)` with the call's source info. The MIR is built
//! without overflow checks (see `CompilerCalls::config`), so the user's own `a + b` is also `Add(a, b)`, and VeriFast refuses its
//! overflow. A lowered wrapping intrinsic must not be refused (it wraps), and the user's `a + b` must stay refused. So the MIR
//! before the lowering (`mir_promoted`, whose provider is wrapped here) is read: an `Add` (Sub, Mul) statement of an exported body
//! with span s is a lowered wrapping intrinsic only if, for that body, operator and s,
//! - the MIR before the lowering has at least one call of the wrapping intrinsic whose terminator has span s,
//! - it has no `Add` (Sub, Mul) statement with span s, and
//! - the exported body has exactly as many `Add` (Sub, Mul) statements with span s as there were such calls.
//! Each lowered call gives one statement with its span, and no other pass between the two makes `Add`, `Sub` or `Mul` statements
//! from these calls. If any condition fails, the statement is exported as the plain operator, which VeriFast checks for overflow:
//! that is never unsound, only incomplete.

use rustc_middle::mir;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::LocalDefId;
use rustc_span::{sym, Span};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

type MirPromotedProvider = for<'tcx> fn(
    TyCtxt<'tcx>,
    rustc_middle::queries::mir_promoted::LocalKey<'tcx>,
) -> rustc_middle::queries::mir_promoted::ProvidedValue<'tcx>;

/// rustc's own provider of `mir_promoted`.
static ORIGINAL_MIR_PROMOTED: OnceLock<MirPromotedProvider> = OnceLock::new();

#[derive(Default)]
struct BodyInfo {
    /// The span of each call of a wrapping intrinsic, with the operator it is lowered to.
    wrapping_calls: Vec<(Span, mir::BinOp)>,
    /// The span of each `Add`, `Sub` and `Mul` statement, with its operator.
    plain_ops: Vec<(Span, mir::BinOp)>,
}

static BODY_INFOS: Mutex<Option<HashMap<LocalDefId, BodyInfo>>> = Mutex::new(None);

/// Wraps the provider of `mir_promoted` (called from `CompilerCalls::config`, through `override_queries`).
pub fn override_queries(_session: &rustc_session::Session, providers: &mut rustc_middle::util::Providers) {
    let _ = ORIGINAL_MIR_PROMOTED.set(providers.queries.mir_promoted);
    providers.queries.mir_promoted = mir_promoted;
}

fn wrapping_op_of_intrinsic(name: rustc_span::Symbol) -> Option<mir::BinOp> {
    if name == sym::wrapping_add {
        Some(mir::BinOp::Add)
    } else if name == sym::wrapping_sub {
        Some(mir::BinOp::Sub)
    } else if name == sym::wrapping_mul {
        Some(mir::BinOp::Mul)
    } else {
        None
    }
}

fn is_add_sub_mul(op: mir::BinOp) -> bool {
    matches!(op, mir::BinOp::Add | mir::BinOp::Sub | mir::BinOp::Mul)
}

fn mir_promoted<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
) -> rustc_middle::queries::mir_promoted::ProvidedValue<'tcx> {
    let original = ORIGINAL_MIR_PROMOTED.get().expect("the original provider of mir_promoted is set in override_queries");
    let result = original(tcx, def);
    let mut info = BodyInfo::default();
    {
        let body = result.0.borrow();
        for bb in body.basic_blocks.iter() {
            for statement in &bb.statements {
                if let mir::StatementKind::Assign(assign) = &statement.kind {
                    if let mir::Rvalue::BinaryOp(op, _) = &assign.1 {
                        if is_add_sub_mul(*op) {
                            info.plain_ops.push((statement.source_info.span, *op));
                        }
                    }
                }
            }
            let terminator = bb.terminator();
            if let mir::TerminatorKind::Call { func, .. } = &terminator.kind {
                if let Some((callee, _)) = func.const_fn_def() {
                    if let Some(intrinsic) = tcx.intrinsic(callee) {
                        if let Some(op) = wrapping_op_of_intrinsic(intrinsic.name) {
                            info.wrapping_calls.push((terminator.source_info.span, op));
                        }
                    }
                }
            }
        }
    }
    let mut infos = BODY_INFOS.lock().unwrap();
    infos.get_or_insert_with(HashMap::new).insert(def, info);
    result
}

/// Whether the statement `_ = op(_, _)` with span `span` of the exported body `body` is a lowered call of a wrapping intrinsic
/// (see the module comment).
pub fn is_lowered_wrapping_intrinsic(body: &mir::Body<'_>, span: Span, op: mir::BinOp) -> bool {
    if !is_add_sub_mul(op) || body.source.promoted.is_some() {
        return false;
    }
    let Some(def) = body.source.def_id().as_local() else { return false };
    let infos = BODY_INFOS.lock().unwrap();
    let Some(info) = infos.as_ref().and_then(|infos| infos.get(&def)) else { return false };
    let count = |list: &Vec<(Span, mir::BinOp)>| list.iter().filter(|(s, o)| *s == span && *o == op).count();
    let calls = count(&info.wrapping_calls);
    if calls == 0 || count(&info.plain_ops) != 0 {
        return false;
    }
    let in_body = body
        .basic_blocks
        .iter()
        .flat_map(|bb| bb.statements.iter())
        .filter(|statement| {
            statement.source_info.span == span
                && matches!(&statement.kind, mir::StatementKind::Assign(assign)
                    if matches!(&assign.1, mir::Rvalue::BinaryOp(o, _) if *o == op))
        })
        .count();
    in_body == calls
}
