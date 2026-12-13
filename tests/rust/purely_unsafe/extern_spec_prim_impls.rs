// Calls methods specified in extern_spec_prim_impls.rsspec, which declares
// `impl` blocks for `[T]`, `[T; N]`, `*const [T]` and `*mut [T]`.

unsafe fn slice_is_empty(s: &[u8]) -> bool
//@ req true;
//@ ens result == (s.len() == 0);
{
    s.is_empty()
}

// `a.as_slice()` implicitly reborrows `*a`, which VeriFast verifies as a call of
// `reborrow_ref_implicit`; hence the `ref_initialized_` precondition.
unsafe fn array_as_slice(a: &[u8; 4]) -> &[u8]
//@ req [_]frac_borrow(?k, ref_initialized_(a)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& result as *u8 == a as *u8 &*& result.len() == 4;
{
    a.as_slice()
}

unsafe fn const_slice_ptr_is_empty(p: *const [u8]) -> bool
//@ req true;
//@ ens result == (p.len() == 0);
{
    p.is_empty()
}

unsafe fn mut_slice_ptr_is_empty(p: *mut [u8]) -> bool
//@ req true;
//@ ens result == (p.len() == 0);
{
    p.is_empty()
}
