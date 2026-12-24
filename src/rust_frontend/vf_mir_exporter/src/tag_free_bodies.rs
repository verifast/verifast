//! Checks that the ghost command tags change nothing that rustc decides after macro expansion: what each name resolves
//! to, the type of each local and expression, which function or method each call calls, the values of constants, and
//! the control flow of each body.
//!
//! tag_free_expansion compares the two expanded crates (with and without the tags) as text. Equal text is not enough:
//! - two macros can expand to the same text, with the same hygiene marks, and still resolve a name differently (a
//!   `macro_rules` local resolves where the macro is defined, a `macro` item at its definition site), so a tag that makes
//!   a macro call one macro instead of the other changes which local or fn is used;
//! - the text comparison has to treat `e` and `e;` as equal for a block-like `e` right before a ghost command (see
//!   tag_free_expansion), which is right only if `e` has type `()`, and that is known only after type checking;
//! - a tag shifts the columns of the code after it on its line, and the value of `Location::caller()` in a constant
//!   comes from the column of the call.
//!
//! SOUNDNESS: so the reference session (see tag_free_expansion), which compiles the files without the tags, also runs
//! rustc's analysis, and both sessions print, for every body of the crate (fns, closures, consts, statics, inline consts,
//! anonymous consts, and their promoted constants), the MIR that VeriFast reads (the MIR after drop elaboration):
//! - the locals with their types, and the debug info that names the user's variables;
//! - every statement and terminator, without spans, with every type, every callee (a `FnDef` type), every ADT and closure
//!   named by the path of its definition, including its disambiguator (so two items with the same name differ);
//! - the value of every constant that VeriFast evaluates (as VeriFast does it, with the body's typing environment), with
//!   the contents of the memory it points to, and, in a body that rustc evaluates at compile time, the location (file,
//!   line, column) that `Location::caller()` would see at each call that takes one;
//! - the control flow, with the blocks numbered in the order in which a depth-first walk from the start reaches them.
//!
//! No other source positions are printed (a tag shifts the columns after it): in particular not the ones that rustc
//! writes into the names of closures and of some impls, whose definition paths say which one they are. So panic
//! locations at run time are not compared: they only go into panic messages.
//!
//! Also every item's signature: an ADT's variants and field types, a fn's signature, a const's or static's type, an
//! impl's trait and self type, and the where clauses of each.
//!
//! The two prints must be equal. In the session with the tags, the calls of the tag fn are taken out first (each
//! becomes a goto to its return block). Some differences that a tag makes change nothing that the program does. They
//! are normalized away, in both sessions, by rewrites that keep what the body does:
//! - blocks that the start does not reach are left out (the tag call's unwind edge can be the only way to a cleanup
//!   block); a block that only goes to another block, and two blocks of which the second is reached only from the first,
//!   are one block (the tag call splits a block in two); a switch whose targets are all the same block is a goto;
//! - a switch on a drop flag (a bool local whose address is not taken, that only gets constants and is only read by
//!   switches) whose value is the same on every path that reaches it is a goto. The tag call's unwind edge can make a
//!   drop on a shared cleanup path conditional, since the tag runs before a move;
//! - a local (not an argument) whose address is not taken, that is never read and only gets constants, is left out with
//!   its assignments and storage markers (such as a drop flag that only the tag's unwind path needed);
//! - an assignment of `()` to a local of type `()` whose address is not taken, and the storage markers of such a local,
//!   are left out, and all such locals are one (the return place, if it is one of them). A unit value carries nothing.
//!   A block-like expression `e` of type `()` right before a tag is a statement, so its value goes to a temporary, while
//!   without the tag it is the block's tail and its value goes to the block's destination;
//! - in a run of storage markers of one kind with nothing in between, the order does not matter. A tag after a block's
//!   tail makes it a statement, whose temporaries end before the block's locals instead of after them. (Drops are not
//!   reordered: if a temporary with a destructor is dropped at another point, the bodies differ.)

use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_index::IndexVec;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::{MutVisitor, PlaceContext, TyContext, Visitor};
use rustc_middle::mir::{self, BasicBlock, Body, ConstValue, Local, Location, Operand, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeSuperVisitable, TypeVisitable, TypeVisitor};
use rustc_span::Span;
use std::collections::{BTreeMap, HashMap, HashSet};

/// What one session decided about the crate: a print for each body and item, by the path of its definition.
pub struct Analysed {
    entries: BTreeMap<String, (Span, String)>,
}

/// The paths of the definitions that a type or a clause names, in the order in which they are first seen.
struct Defs<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    out: &'a mut Vec<String>,
}

impl<'a, 'tcx> Defs<'a, 'tcx> {
    fn push(&mut self, def_id: DefId) {
        let path = self.tcx.def_path_debug_str(def_id);
        if !self.out.contains(&path) {
            self.out.push(path);
        }
    }
}

impl<'a, 'tcx> TypeVisitor<TyCtxt<'tcx>> for Defs<'a, 'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        match *t.kind() {
            ty::Adt(adt, _) => self.push(adt.did()),
            ty::Foreign(def_id) => self.push(def_id.into()),
            ty::FnDef(def_id, _) => self.push(def_id.into()),
            ty::Closure(def_id, _) => self.push(def_id.into()),
            ty::CoroutineClosure(def_id, _) => self.push(def_id.into()),
            ty::Coroutine(def_id, _) => self.push(def_id.into()),
            ty::CoroutineWitness(def_id, _) => self.push(def_id.into()),
            ty::Alias(_, alias_ty) => {
                let def_id = match alias_ty.kind {
                    ty::AliasTyKind::Projection { def_id }
                    | ty::AliasTyKind::Inherent { def_id }
                    | ty::AliasTyKind::Opaque { def_id }
                    | ty::AliasTyKind::Free { def_id } => def_id,
                };
                self.push(def_id.into());
            }
            ty::Dynamic(preds, _) => {
                for pred in preds.iter() {
                    match pred.skip_binder() {
                        ty::ExistentialPredicate::Trait(trait_ref) => self.push(trait_ref.def_id.into()),
                        ty::ExistentialPredicate::Projection(proj) => self.push(proj.def_id.into()),
                        ty::ExistentialPredicate::AutoTrait(def_id) => self.push(def_id.into()),
                    }
                }
            }
            _ => {}
        }
        t.super_visit_with(self)
    }
    fn visit_const(&mut self, c: ty::Const<'tcx>) {
        if let ty::ConstKind::Alias(_, alias) = c.kind() {
            let def_id: DefId = match alias.kind {
                ty::AliasConstKind::Projection { def_id } => def_id.into(),
                ty::AliasConstKind::InherentSelf { def_id } | ty::AliasConstKind::InherentImpl { def_id } => def_id.into(),
                ty::AliasConstKind::Free { def_id } => def_id.into(),
                ty::AliasConstKind::Anon { def_id } => def_id.into(),
            };
            self.push(def_id);
        }
        c.super_visit_with(self)
    }
}

fn defs_of<'tcx, T: TypeVisitable<TyCtxt<'tcx>>>(tcx: TyCtxt<'tcx>, value: T, out: &mut Vec<String>) {
    value.visit_with(&mut Defs { tcx, out });
}

/// `s` with each `alloc<number>` (an allocation id, which depends on the order of interning) replaced by `alloc?`, and
/// the source positions that rustc prints in the names of closures, coroutines and some impls (`{closure@file:l:c}`,
/// `<impl at file:l:c>`) replaced by `?`: a tag earlier on the line shifts them. What an allocation holds is printed by
/// describe_alloc, and which closure or impl it is by the list of definitions.
fn without_alloc_ids(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let position_follows = (bytes[i] == b'@' && ["closure", "coroutine", "block"].iter().any(|w| s[..i].ends_with(w)))
            || s[i..].starts_with("<impl at ");
        if position_follows {
            let (open, close) = if bytes[i] == b'@' { ("@", b'}') } else { ("<impl at ", b'>') };
            if let Some(end) = bytes[i..].iter().position(|b| *b == close) {
                out.push_str(open);
                out.push('?');
                i += end;
                continue;
            }
        }
        let starts_word = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if starts_word && s[i..].starts_with("alloc") && bytes.get(i + 5).is_some_and(|b| b.is_ascii_digit()) {
            let mut j = i + 5;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            out.push_str("alloc?");
            i = j;
            continue;
        }
        let c = s[i..].chars().next().unwrap();
        out.push(c);
        i += c.len_utf8();
    }
    out
}

/// What a constant allocation holds: its bytes, and what each pointer in it points to.
fn describe_alloc(tcx: TyCtxt<'_>, id: AllocId, depth: usize, out: &mut String) {
    if depth > 8 {
        out.push_str("..");
        return;
    }
    match tcx.try_get_global_alloc(id) {
        None => out.push_str("<no alloc>"),
        Some(GlobalAlloc::Function { instance }) => {
            let mut defs = Vec::new();
            defs_of(tcx, instance.args, &mut defs);
            out.push_str(&format!("fn {:?} {} [{}]", instance, tcx.def_path_debug_str(instance.def_id()), defs.join(", ")))
        }
        Some(GlobalAlloc::VTable(ty, preds)) => {
            let mut defs = Vec::new();
            defs_of(tcx, ty, &mut defs);
            defs_of(tcx, preds, &mut defs);
            out.push_str(&format!("vtable {:?} {:?} [{}]", ty, preds, defs.join(", ")))
        }
        Some(GlobalAlloc::Static(def_id)) => out.push_str(&format!("static {}", tcx.def_path_debug_str(def_id))),
        Some(GlobalAlloc::TypeId { ty }) => {
            let mut defs = Vec::new();
            defs_of(tcx, ty, &mut defs);
            out.push_str(&format!("type id {:?} [{}]", ty, defs.join(", ")))
        }
        Some(GlobalAlloc::Memory(alloc)) => {
            let alloc = alloc.inner();
            let bytes = alloc.inspect_with_uninit_and_ptr_outside_interpreter(0..alloc.len());
            out.push_str(&format!("mem {:?} {:?} {:?} [", alloc.mutability, alloc.align, bytes));
            for (offset, prov) in alloc.provenance().ptrs().iter() {
                out.push_str(&format!("{}: ", offset.bytes()));
                describe_alloc(tcx, prov.alloc_id(), depth + 1, out);
                out.push_str("; ");
            }
            out.push(']');
        }
    }
}

fn describe_value(tcx: TyCtxt<'_>, value: &ConstValue, out: &mut String) {
    match value {
        ConstValue::Scalar(Scalar::Int(int)) => out.push_str(&format!("{:?}", int)),
        ConstValue::Scalar(Scalar::Ptr(ptr, size)) => {
            let (prov, offset) = ptr.into_raw_parts();
            out.push_str(&format!("ptr({}, {}) -> ", offset.bytes(), size));
            describe_alloc(tcx, prov.alloc_id(), 0, out);
        }
        ConstValue::ZeroSized => out.push_str("zst"),
        ConstValue::Slice { alloc_id, meta } => {
            out.push_str(&format!("slice({}) -> ", meta));
            describe_alloc(tcx, *alloc_id, 0, out);
        }
        ConstValue::Indirect { alloc_id, offset } => {
            out.push_str(&format!("indirect({}) -> ", offset.bytes()));
            describe_alloc(tcx, *alloc_id, 0, out);
        }
    }
}

/// Where `Location::caller()` would point for a call with this span (as rustc computes it).
fn caller_location(tcx: TyCtxt<'_>, span: Span) -> String {
    let topmost = span.ctxt().outer_expn().expansion_cause().unwrap_or(span);
    let loc = tcx.sess.source_map().lookup_char_pos(topmost.lo());
    let file = loc.file.name.display(rustc_span::RemapPathScopeComponents::MACRO).to_string_lossy().into_owned();
    format!("{}:{}:{}", file, loc.line, loc.col_display + 1)
}

/// Whether a call of `func` can see the caller's location (a `#[track_caller]` fn or the `caller_location` intrinsic),
/// or might (the callee cannot be resolved here).
fn takes_caller_location<'tcx>(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, func: &Operand<'tcx>) -> bool {
    let Some((def_id, args)) = func.const_fn_def() else { return true };
    if tcx.intrinsic(def_id).is_some_and(|i| i.name.as_str() == "caller_location") {
        return true;
    }
    match ty::Instance::try_resolve(tcx, typing_env, def_id, args) {
        Ok(Some(instance)) => instance.def.requires_caller_location(tcx),
        _ => true,
    }
}

/// Collects, for one statement or terminator, the definitions it names and the values of its constants.
struct Notes<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    defs: Vec<String>,
    values: Vec<String>,
}

impl<'tcx> Visitor<'tcx> for Notes<'tcx> {
    fn visit_ty(&mut self, ty: Ty<'tcx>, _: TyContext) {
        defs_of(self.tcx, ty, &mut self.defs);
    }
    fn visit_args(&mut self, args: &ty::GenericArgsRef<'tcx>, _: Location) {
        defs_of(self.tcx, *args, &mut self.defs);
    }
    fn visit_ty_const(&mut self, ct: ty::Const<'tcx>, _: Location) {
        defs_of(self.tcx, ct, &mut self.defs);
    }
    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: Location) {
        if let Rvalue::Aggregate(kind, _) = rvalue {
            match **kind {
                mir::AggregateKind::Adt(def_id, _, args, _, _)
                | mir::AggregateKind::Closure(def_id, args)
                | mir::AggregateKind::Coroutine(def_id, args)
                | mir::AggregateKind::CoroutineClosure(def_id, args) => {
                    let path = self.tcx.def_path_debug_str(def_id);
                    if !self.defs.contains(&path) {
                        self.defs.push(path);
                    }
                    defs_of(self.tcx, args, &mut self.defs);
                }
                _ => {}
            }
        }
        self.super_rvalue(rvalue, location);
    }
    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: Location) {
        let mut value = String::new();
        match constant.const_ {
            mir::Const::Val(ref v, _) => describe_value(self.tcx, v, &mut value),
            mir::Const::Unevaluated(uv, _) => {
                let path = self.tcx.def_path_debug_str(uv.def);
                if !self.defs.contains(&path) {
                    self.defs.push(path);
                }
                // As VeriFast evaluates it (see encode_const).
                match constant.const_.eval(self.tcx, self.typing_env, Span::default()) {
                    Ok(v) => describe_value(self.tcx, &v, &mut value),
                    Err(_) => value.push_str("not evaluated"),
                }
            }
            mir::Const::Ty(..) => match constant.const_.eval(self.tcx, self.typing_env, Span::default()) {
                Ok(v) => describe_value(self.tcx, &v, &mut value),
                Err(_) => value.push_str("not evaluated"),
            },
        }
        self.values.push(without_alloc_ids(&value));
        self.super_const_operand(constant, location);
    }
}

/// Renumbers the locals.
struct Renumber<'tcx> {
    tcx: TyCtxt<'tcx>,
    map: IndexVec<Local, Local>,
}

impl<'tcx> MutVisitor<'tcx> for Renumber<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }
    fn visit_local(&mut self, local: &mut Local, _: PlaceContext, _: Location) {
        *local = self.map[*local];
    }
}

/// How the locals are used in the blocks that are visited: whose address is taken, which are read (any use other than
/// a store of the whole local or a storage marker), and which get a store of anything but a constant.
#[derive(Default)]
struct Uses {
    borrowed: HashSet<Local>,
    read: HashSet<Local>,
    stored_non_constant: HashSet<Local>,
    /// How many times each local is read, and how many of those are as the discriminant of a switch.
    reads: HashMap<Local, usize>,
    switch_reads: HashMap<Local, usize>,
}

impl Uses {
    fn of_reachable(body: &Body<'_>, reachable: &HashSet<BasicBlock>) -> Uses {
        let mut uses = Uses::default();
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if reachable.contains(&bb) {
                uses.visit_basic_block_data(bb, data);
                if let TerminatorKind::SwitchInt { discr: Operand::Copy(p) | Operand::Move(p), .. } = &data.terminator().kind {
                    if let Some(local) = p.as_local() {
                        *uses.switch_reads.entry(local).or_default() += 1;
                    }
                }
            }
        }
        for vdi in &body.var_debug_info {
            uses.visit_var_debug_info(vdi);
        }
        uses
    }
}

/// Whether the rvalue is a value that is already known (not a constant that rustc still has to evaluate, which could
/// fail).
fn is_value(rvalue: &Rvalue<'_>) -> bool {
    matches!(rvalue, Rvalue::Use(Operand::Constant(c), _) if matches!(c.const_, mir::Const::Val(..)))
}

/// The blocks that the start reaches.
fn reachable_blocks(body: &Body<'_>) -> HashSet<BasicBlock> {
    let mut reachable = HashSet::new();
    let mut stack = vec![mir::START_BLOCK];
    while let Some(bb) = stack.pop() {
        if reachable.insert(bb) {
            stack.extend(body.basic_blocks[bb].terminator().successors());
        }
    }
    reachable
}

/// Drop flags: a local of type bool whose address is not taken, that only gets constants, and that is only read by
/// switches. Where every path to a switch on such a flag gives it the same value, the switch is a goto. (The unwind edge
/// of a tag call can make a drop on a cleanup path conditional, since the tag runs before a move; without that edge, the
/// flag is the same constant on every path that is left.)
fn fold_drop_flags(body: &mut Body<'_>) {
    let reachable = reachable_blocks(body);
    let uses = Uses::of_reachable(body, &reachable);
    let flags: Vec<Local> = body
        .local_decls
        .iter_enumerated()
        .filter(|(local, decl)| {
            local.as_usize() > body.arg_count
                && decl.ty.is_bool()
                && !uses.borrowed.contains(local)
                && !uses.stored_non_constant.contains(local)
                && uses.reads.get(local) == uses.switch_reads.get(local)
        })
        .map(|(local, _)| local)
        .collect();
    if flags.is_empty() {
        return;
    }
    let index: HashMap<Local, usize> = flags.iter().enumerate().map(|(i, l)| (*l, i)).collect();
    // For each flag: None if it is not known, Some(v) if it is v on every path. A block that has no entry yet is not
    // reached yet.
    type State = Vec<Option<bool>>;
    let transfer = |data: &mir::BasicBlockData<'_>, state: &mut State| {
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                if let (Some(i), Rvalue::Use(Operand::Constant(c), _)) = (place.as_local().and_then(|l| index.get(&l)), rvalue) {
                    state[*i] = c.const_.try_to_bool();
                }
            }
        }
    };
    let mut entry: HashMap<BasicBlock, State> = HashMap::new();
    entry.insert(mir::START_BLOCK, vec![None; flags.len()]);
    let mut work = vec![mir::START_BLOCK];
    while let Some(bb) = work.pop() {
        let mut state = entry[&bb].clone();
        transfer(&body.basic_blocks[bb], &mut state);
        for succ in body.basic_blocks[bb].terminator().successors() {
            let changed = match entry.get_mut(&succ) {
                None => {
                    entry.insert(succ, state.clone());
                    true
                }
                Some(old) => {
                    let mut changed = false;
                    for (o, n) in old.iter_mut().zip(state.iter()) {
                        if o.is_some() && *o != *n {
                            *o = None;
                            changed = true;
                        }
                    }
                    changed
                }
            };
            if changed {
                work.push(succ);
            }
        }
    }
    for (bb, data) in body.basic_blocks.as_mut().iter_enumerated_mut() {
        let Some(state) = entry.get(&bb) else { continue };
        let mut state = state.clone();
        transfer(data, &mut state);
        let term = data.terminator.as_mut().unwrap();
        if let TerminatorKind::SwitchInt { discr: Operand::Copy(p) | Operand::Move(p), targets } = &term.kind {
            if let Some(Some(value)) = p.as_local().and_then(|l| index.get(&l)).map(|i| state[*i]) {
                term.kind = TerminatorKind::Goto { target: targets.target_for_value(value as u128) };
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for Uses {
    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: Location) {
        if let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = rvalue {
            self.borrowed.insert(place.local);
        }
        self.super_rvalue(rvalue, location);
    }
    fn visit_assign(&mut self, place: &mir::Place<'tcx>, rvalue: &Rvalue<'tcx>, location: Location) {
        if !is_value(rvalue) {
            self.stored_non_constant.insert(place.local);
        }
        self.super_assign(place, rvalue, location);
    }
    fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
        use rustc_middle::mir::visit::{MutatingUseContext, NonUseContext};
        match context {
            PlaceContext::MutatingUse(MutatingUseContext::Store)
            | PlaceContext::NonUse(NonUseContext::StorageLive | NonUseContext::StorageDead) => {}
            _ => {
                self.read.insert(local);
                *self.reads.entry(local).or_default() += 1;
            }
        }
    }
}

/// Whether the operand is a call of the crate's `VeriFast_ghost_command` (the preprocessor's tag).
fn is_tag_fn(tcx: TyCtxt<'_>, func: &Operand<'_>) -> bool {
    func.const_fn_def().is_some_and(|(def_id, _)| {
        def_id.is_local()
            && tcx.item_name(def_id).as_str() == "VeriFast_ghost_command"
            && tcx.parent(def_id) == rustc_hir::def_id::CRATE_DEF_ID.to_def_id()
    })
}

/// Prints a body as described in the module comment. `erase_tags`: take the tag calls out first. `at_compile_time`:
/// rustc evaluates the body at compile time, so the caller locations of its calls are printed.
fn print_body<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, erase_tags: bool, at_compile_time: bool, out: &mut String) {
    let typing_env = body.typing_env(tcx);
    let mut body = body.clone();
    if erase_tags {
        for data in body.basic_blocks.as_mut().iter_mut() {
            let term = data.terminator.as_mut().unwrap();
            if let TerminatorKind::Call { func, args, target: Some(target), .. } = &term.kind {
                if args.is_empty() && is_tag_fn(tcx, func) {
                    term.kind = TerminatorKind::Goto { target: *target };
                }
            }
        }
    }
    fold_drop_flags(&mut body);
    let uses = Uses::of_reachable(&body, &reachable_blocks(&body));
    // See the module comment. Other than the arguments, and only if their address is not taken: the locals of type `()`,
    // and the locals that are never read and only get constants (such as the drop flags that only the unwind path of a
    // tag needed).
    let candidate = |local: Local| {
        (local.as_usize() == 0 || local.as_usize() > body.arg_count) && !uses.borrowed.contains(&local)
    };
    let unit: IndexVec<Local, bool> =
        body.local_decls.iter_enumerated().map(|(local, decl)| candidate(local) && decl.ty.is_unit()).collect();
    let dead: IndexVec<Local, bool> = body
        .local_decls
        .indices()
        .map(|local| {
            candidate(local)
                && local.as_usize() != 0
                && !uses.read.contains(&local)
                && !uses.stored_non_constant.contains(&local)
        })
        .collect();
    let erased: IndexVec<Local, bool> = unit.iter().zip(dead.iter()).map(|(u, d)| *u || *d).collect();
    let is_unit_local = |place: &mir::Place<'_>| place.as_local().is_some_and(|l| unit[l]);
    for data in body.basic_blocks.as_mut().iter_mut() {
        data.statements.retain(|stmt| match &stmt.kind {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => !erased[*l],
            StatementKind::Nop => false,
            StatementKind::Assign(assign) => {
                let (place, rvalue) = &**assign;
                if place.as_local().is_some_and(|l| dead[l]) {
                    return false;
                }
                let unit_value = match rvalue {
                    Rvalue::Use(Operand::Constant(c), _) => is_value(rvalue) && c.const_.ty().is_unit(),
                    Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _) => is_unit_local(p),
                    Rvalue::Aggregate(kind, ops) => matches!(**kind, mir::AggregateKind::Tuple) && ops.is_empty(),
                    _ => false,
                };
                !(is_unit_local(place) && unit_value)
            }
            _ => true,
        });
    }
    // The return place stays `_0` (rustc's MutVisitor does not let it be renumbered). The other erased locals are one:
    // `_0` if it is a unit local itself (all unit values are the same), else a new local after the kept ones.
    let unit_return = unit[Local::from_usize(0)];
    let kept = 1 + erased.iter().skip(1).filter(|e| !**e).count();
    let sentinel = if unit_return { 0 } else { kept };
    let mut next = 0;
    let map: IndexVec<Local, Local> = erased
        .iter_enumerated()
        .map(|(local, e)| {
            if *e && local.as_usize() != 0 {
                Local::from_usize(sentinel)
            } else {
                next += 1;
                Local::from_usize(next - 1)
            }
        })
        .collect();
    let mut renumber = Renumber { tcx, map };
    for (bb, data) in body.basic_blocks.as_mut().iter_enumerated_mut() {
        renumber.visit_basic_block_data(bb, data);
    }
    for vdi in body.var_debug_info.iter_mut() {
        renumber.visit_var_debug_info(vdi);
    }

    // Locals.
    for (local, decl) in body.local_decls.iter_enumerated() {
        if erased[local] && local.as_usize() != 0 {
            continue;
        }
        let mut defs = Vec::new();
        defs_of(tcx, decl.ty, &mut defs);
        out.push_str(&format!("let {:?} {:?}: {:?} [{}]\n", decl.mutability, renumber.map[local], decl.ty, defs.join(", ")));
    }
    out.push_str(&format!("let {:?}: () (the unit locals)\n", Local::from_usize(sentinel)));
    for vdi in &body.var_debug_info {
        out.push_str(&format!("debug {} => {:?} {:?}\n", vdi.name, vdi.value, vdi.argument_index));
    }

    // Control flow (see the module comment).
    let blocks = &body.basic_blocks;
    let goto_target = |bb: BasicBlock| -> Option<BasicBlock> {
        let term = &blocks[bb].terminator().kind;
        match term {
            TerminatorKind::Goto { target } => Some(*target),
            _ => None,
        }
    };
    let follow = |mut bb: BasicBlock| -> BasicBlock {
        let mut seen = HashSet::new();
        while blocks[bb].statements.is_empty() && seen.insert(bb) {
            match goto_target(bb) {
                Some(target) if target != bb => bb = target,
                _ => break,
            }
        }
        bb
    };
    // The successors of a block, through blocks that only go to another one. A switch whose targets are all the same
    // block is a goto.
    let successors = |bb: BasicBlock| -> Vec<BasicBlock> {
        let succ: Vec<BasicBlock> = blocks[bb].terminator().successors().map(&follow).collect();
        if matches!(blocks[bb].terminator().kind, TerminatorKind::SwitchInt { .. }) && succ.windows(2).all(|w| w[0] == w[1]) {
            succ.into_iter().take(1).collect()
        } else {
            succ
        }
    };
    let is_goto = |bb: BasicBlock| -> bool {
        matches!(blocks[bb].terminator().kind, TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. })
            && successors(bb).len() == 1
    };
    let start = follow(mir::START_BLOCK);
    let mut reachable = Vec::new();
    {
        let mut seen = HashSet::new();
        let mut stack = vec![start];
        while let Some(bb) = stack.pop() {
            if seen.insert(bb) {
                reachable.push(bb);
                stack.extend(successors(bb));
            }
        }
    }
    let mut preds: HashMap<BasicBlock, usize> = HashMap::new();
    for bb in &reachable {
        for s in successors(*bb) {
            *preds.entry(s).or_default() += 1;
        }
    }
    // Chains of blocks that are one block, in depth-first order from the start.
    let mut chains: Vec<Vec<BasicBlock>> = Vec::new();
    let mut id: HashMap<BasicBlock, usize> = HashMap::new();
    let mut visited = HashSet::new();
    let mut stack = vec![start];
    while let Some(head) = stack.pop() {
        if !visited.insert(head) {
            continue;
        }
        let mut chain = vec![head];
        let mut last = head;
        while is_goto(last) {
            let target = successors(last)[0];
            if target == start || preds[&target] != 1 || visited.contains(&target) {
                break;
            }
            visited.insert(target);
            chain.push(target);
            last = target;
        }
        id.insert(head, chains.len());
        chains.push(chain);
        let succ = successors(last);
        stack.extend(succ.into_iter().rev());
    }
    for chain in &chains {
        out.push_str(&format!("bb{}{}:\n", id[&chain[0]], if blocks[chain[0]].is_cleanup { " (cleanup)" } else { "" }));
        // In a run of storage markers of one kind, with nothing in between, the order does not matter. (A tag after a
        // block's tail makes the tail a statement, whose temporaries end before the block's locals instead of after.)
        let mut stmts: Vec<&mir::Statement<'_>> = chain.iter().flat_map(|bb| blocks[*bb].statements.iter()).collect();
        let marker = |stmt: &mir::Statement<'_>| match stmt.kind {
            StatementKind::StorageLive(l) => Some((0, l)),
            StatementKind::StorageDead(l) => Some((1, l)),
            _ => None,
        };
        let mut i = 0;
        while i < stmts.len() {
            let Some((kind, _)) = marker(stmts[i]) else {
                i += 1;
                continue;
            };
            let mut j = i;
            while j < stmts.len() && marker(stmts[j]).is_some_and(|(k, _)| k == kind) {
                j += 1;
            }
            stmts[i..j].sort_by_key(|stmt| marker(stmt).unwrap().1);
            i = j;
        }
        for stmt in stmts {
            let mut notes = Notes { tcx, typing_env, defs: Vec::new(), values: Vec::new() };
            notes.visit_statement(stmt, Location::START);
            out.push_str(&format!(
                "  {} [{}] [{}]\n",
                without_alloc_ids(&format!("{:?}", stmt.kind)),
                notes.defs.join(", "),
                notes.values.join(", ")
            ));
        }
        let last = *chain.last().unwrap();
        let term = blocks[last].terminator();
        if is_goto(last) {
            out.push_str(&format!("  goto -> bb{}\n", id[&successors(last)[0]]));
            continue;
        }
        let mut notes = Notes { tcx, typing_env, defs: Vec::new(), values: Vec::new() };
        notes.visit_terminator(term, Location::START);
        let mut kind = term.kind.clone();
        kind.successors_mut(|bb| *bb = BasicBlock::from_usize(id[&follow(*bb)]));
        let mut location = String::new();
        if let TerminatorKind::Call { func, fn_span, .. } = &term.kind {
            if at_compile_time && takes_caller_location(tcx, typing_env, func) {
                location = format!(" at {}", caller_location(tcx, *fn_span));
            }
        }
        out.push_str(&format!(
            "  {}{} [{}] [{}]\n",
            without_alloc_ids(&format!("{:?}", kind)),
            location,
            notes.defs.join(", "),
            notes.values.join(", ")
        ));
    }
}

fn print_clauses(tcx: TyCtxt<'_>, def_id: DefId, out: &mut String) {
    let generics = tcx.generics_of(def_id);
    for param in &generics.own_params {
        out.push_str(&format!("param {} {:?}\n", param.name, param.kind));
    }
    for (clause, _) in tcx.clauses_of(def_id).clauses {
        let mut defs = Vec::new();
        defs_of(tcx, *clause, &mut defs);
        if let Some(trait_clause) = clause.as_trait_clause() {
            defs.push(tcx.def_path_debug_str(trait_clause.def_id()));
        }
        if let Some(proj) = clause.as_projection_clause() {
            defs.push(tcx.def_path_debug_str(proj.item_def_id()));
        }
        out.push_str(&format!("where {:?} [{}]\n", clause, defs.join(", ")));
    }
}

fn print_ty<'tcx>(tcx: TyCtxt<'tcx>, label: &str, ty: Ty<'tcx>, out: &mut String) {
    let mut defs = Vec::new();
    defs_of(tcx, ty, &mut defs);
    out.push_str(&format!("{} {:?} [{}]\n", label, ty, defs.join(", ")));
}

/// The signature of an item (see the module comment), or None for a kind of definition that has none of its own.
fn print_item(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<String> {
    let def_id = def.to_def_id();
    let kind = tcx.def_kind(def_id);
    let mut out = format!("{:?}\n", kind);
    match kind {
        DefKind::Struct | DefKind::Enum | DefKind::Union => {
            let adt = tcx.adt_def(def_id);
            out.push_str(&format!("repr {:?}\n", adt.repr()));
            for variant in adt.variants() {
                out.push_str(&format!("variant {} {:?} {:?}\n", variant.name, variant.ctor_kind(), variant.discr));
                if let ty::VariantDiscr::Explicit(d) = variant.discr {
                    out.push_str(&format!("discriminant {}\n", tcx.def_path_debug_str(d)));
                }
                for field in &variant.fields {
                    print_ty(
                        tcx,
                        &format!("field {} {}", field.name, tcx.def_path_debug_str(field.did)),
                        tcx.type_of(field.did).instantiate_identity().skip_norm_wip(),
                        &mut out,
                    );
                }
            }
            print_clauses(tcx, def_id, &mut out);
        }
        DefKind::TyAlias => {
            print_ty(tcx, "type", tcx.type_of(def_id).instantiate_identity().skip_norm_wip(), &mut out);
            print_clauses(tcx, def_id, &mut out);
        }
        DefKind::Fn | DefKind::AssocFn => {
            let sig = tcx.fn_sig(def_id).instantiate_identity().skip_norm_wip();
            let mut defs = Vec::new();
            defs_of(tcx, sig, &mut defs);
            out.push_str(&format!("sig {:?} [{}]\n", sig, defs.join(", ")));
            print_clauses(tcx, def_id, &mut out);
        }
        DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. } => {
            print_ty(tcx, "type", tcx.type_of(def_id).instantiate_identity().skip_norm_wip(), &mut out);
            if !matches!(kind, DefKind::Static { .. }) {
                print_clauses(tcx, def_id, &mut out);
            }
        }
        DefKind::Impl { .. } => {
            print_ty(tcx, "self", tcx.type_of(def_id).instantiate_identity().skip_norm_wip(), &mut out);
            if tcx.impl_is_of_trait(def_id) {
                let header = tcx.impl_trait_header(def_id);
                let trait_ref = header.trait_ref.instantiate_identity().skip_norm_wip();
                let mut defs = vec![tcx.def_path_debug_str(trait_ref.def_id)];
                defs_of(tcx, trait_ref.args, &mut defs);
                out.push_str(&format!(
                    "of {:?} {:?} {:?} {:?} [{}]\n",
                    trait_ref,
                    header.polarity,
                    header.safety,
                    header.constness,
                    defs.join(", ")
                ));
            }
            print_clauses(tcx, def_id, &mut out);
        }
        DefKind::Trait => print_clauses(tcx, def_id, &mut out),
        DefKind::AssocTy if matches!(tcx.def_kind(tcx.parent(def_id)), DefKind::Impl { .. }) => {
            print_ty(tcx, "type", tcx.type_of(def_id).instantiate_identity().skip_norm_wip(), &mut out);
        }
        _ => return None,
    }
    Some(out)
}

fn analyse(tcx: TyCtxt<'_>, erase_tags: bool) -> Analysed {
    let mut entries = BTreeMap::new();
    for def in tcx.iter_local_def_id() {
        if let Some(text) = print_item(tcx, def) {
            entries.insert(format!("item {}", tcx.def_path_debug_str(def.to_def_id())), (tcx.def_span(def), without_alloc_ids(&text)));
        }
    }
    for def in tcx.hir_body_owners() {
        let def_id = def.to_def_id();
        let span = tcx.def_span(def);
        let key = format!("body {}", tcx.def_path_debug_str(def_id));
        let at_compile_time = tcx.hir_body_const_context(def).is_some();
        let mut text = String::new();
        if let Some((value, ty)) = tcx.trivial_const(def_id) {
            print_ty(tcx, "trivial const of type", ty, &mut text);
            describe_value(tcx, &value, &mut text);
            entries.insert(key, (span, text));
            continue;
        }
        let steal = tcx.mir_drops_elaborated_and_const_checked(def);
        if !steal.is_stolen() {
            print_body(tcx, &steal.borrow(), erase_tags, at_compile_time, &mut text);
        } else if at_compile_time {
            text.push_str("(for const evaluation)\n");
            print_body(tcx, tcx.mir_for_ctfe(def_id), erase_tags, at_compile_time, &mut text);
        } else {
            text.push_str("(stolen)\n");
        }
        entries.insert(key.clone(), (span, text));
        for (index, promoted) in tcx.promoted_mir(def_id).iter_enumerated() {
            let mut text = String::new();
            print_body(tcx, promoted, erase_tags, true, &mut text);
            entries.insert(format!("{} promoted {:?}", key, index), (span, text));
        }
    }
    Analysed { entries }
}

/// What the session decided about the crate (see the module comment). `erase_tags`: this is the session with the tags,
/// so the tag calls are taken out first.
pub fn print_analysed_crate(tcx: TyCtxt<'_>, erase_tags: bool) -> Analysed {
    rustc_middle::ty::print::with_no_trimmed_paths!(analyse(tcx, erase_tags))
}

const TAGS_CHANGE_ANALYSIS: &str = "The ghost command tags change the code that rustc compiles here: with them, rustc resolves names, types, calls, constants or control flow differently than without them";

/// Reports an error if what the real session decided (`tagged`) differs from what the reference session decided.
pub fn check(tcx: TyCtxt<'_>, tagged: &Analysed, reference: &Option<Analysed>) {
    let Some(reference) = reference else {
        tcx.dcx().err("Without the ghost command tags, rustc does not compile this crate without errors, so VeriFast cannot check that the tags change nothing else");
        return;
    };
    for (key, (span, text)) in &tagged.entries {
        let note = match reference.entries.get(key) {
            None => format!("`{}` is not there without the tags", key),
            Some((_, other)) if other != text => {
                let (mut a, mut b) = (text.lines(), other.lines());
                let (x, y) = loop {
                    match (a.next(), b.next()) {
                        (Some(x), Some(y)) if x == y => continue,
                        (x, y) => break (x.unwrap_or("").trim().to_owned(), y.unwrap_or("").trim().to_owned()),
                    }
                };
                format!("in `{}`, first difference, with the tags: `{}`; without them: `{}`", key, x, y)
            }
            Some(_) => continue,
        };
        tcx.dcx().struct_span_err(*span, TAGS_CHANGE_ANALYSIS).with_note(note).emit();
        return;
    }
    if let Some(key) = reference.entries.keys().find(|key| !tagged.entries.contains_key(*key)) {
        tcx.dcx().struct_err(TAGS_CHANGE_ANALYSIS).with_note(format!("`{}` is there only without the tags", key)).emit();
    }
}
