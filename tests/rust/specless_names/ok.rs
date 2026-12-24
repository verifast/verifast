// Accepted: under -skip_specless_fns, specless fns with the names of items of the spec files are skipped, as long as no
// verified code uses them. A skipped fn may call another one. The verified fn calls a fn that has a spec.
unsafe fn reborrow_ref_mut_implicit<T>(_x: *mut T) -> *mut T {
    std::ptr::null_mut()
}

fn assume(_b: bool) {}

fn ptr_len(_x: *const [u8]) -> usize {
    unsafe { reborrow_ref_mut_implicit::<u8>(std::ptr::null_mut()); }
    assume(true);
    7
}

fn id(x: u8) -> u8
//@ req true;
//@ ens result == x;
{
    x
}

fn f() -> u8
//@ req true;
//@ ens result == 3;
{
    let mut x = 3u8;
    let r = &mut x;
    *r = id(*r);
    x
}

fn main() {}
