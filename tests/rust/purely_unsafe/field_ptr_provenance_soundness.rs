// Regression test: with assume_no_subobject_provenance (enabled by default in Rust),
// field_ptr_provenance(p, S, off) == p.provenance. Assuming field_ptr_provenance_injective
// would equate distinct pointers p and p + 1 that share the same provenance and derive false.

struct S {
    x: usize,
}

unsafe fn cannot_prove_false(p: *mut S)
//@ req (*p).x |-> ?a &*& (*(p + 1)).x |-> ?b;
//@ ens (*p).x |-> a &*& (*(p + 1)).x |-> b;
{
    //@ let q1 = (&(*p).x as pointer).provenance;
    //@ let q2 = (&(*(p + 1)).x as pointer).provenance;
    //@ assert q1 == q2;
    //@ assert false; //~should_fail
}
