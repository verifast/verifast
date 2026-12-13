// verifast_options{ignore_unwind_paths}
// Dereferencing a Box through a reference to it. MIR first copies the Box out of the reference
// (`deref_copy`) and then dereferences the copy; VeriFast uses the original Box instead.

unsafe fn read_through_box_ref(b: &Box<u8>) -> u8
//@ req [?fs](*b |-> ?bx) &*& [?f]std::boxed::Box_in::<u8, std::alloc::Global>(?t, bx, ?alloc_id, ?v) &*& [?q]lifetime_token(alloc_id.lft);
//@ ens [fs](*b |-> ?bx1) &*& [f]std::boxed::Box_in::<u8, std::alloc::Global>(t, bx1, alloc_id, v) &*& [q]lifetime_token(alloc_id.lft) &*& result == v;
{
    //@ let p = std::boxed::Box_separate_contents(b);
    //@ open_points_to_at_lft(p, q);
    let r = **b;
    //@ close_points_to_at_lft(p);
    //@ std::boxed::Box_unseparate_contents(b);
    r
}

unsafe fn write_through_box_mut_ref(b: &mut Box<u8>)
//@ req *b |-> ?bx &*& std::boxed::Box_in::<u8, std::alloc::Global>(?t, bx, ?alloc_id, _) &*& [?q]lifetime_token(alloc_id.lft);
//@ ens *b |-> ?bx1 &*& std::boxed::Box_in::<u8, std::alloc::Global>(t, bx1, alloc_id, 42) &*& [q]lifetime_token(alloc_id.lft);
{
    //@ let p = std::boxed::Box_separate_contents(b);
    //@ open_points_to_at_lft(p, q);
    **b = 42;
    //@ close_points_to_at_lft(p);
    //@ std::boxed::Box_unseparate_contents(b);
}
