// SOUNDNESS: under -skip_specless_fns, a fn without a spec, at the crate root, with the name of a fn of the prelude
// (aliasing.rsspec's reborrow_ref_mut_implicit, `ens result == x`), was called by that fn's trusted contract. Its body, which
// returns null, was never checked, and f "proved" `result == p`. Now any use of a skipped fn by verified code is refused.
unsafe fn reborrow_ref_mut_implicit<T>(_x: *mut T) -> *mut T {
    std::ptr::null_mut()
}

unsafe fn f(p: *mut u8) -> *mut u8
//@ req p as usize != 0;
//@ ens result == p &*& result as usize != 0;
{
    unsafe { reborrow_ref_mut_implicit::<u8>(p) } //~should_fail
}

fn main() {}
