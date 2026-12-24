// SOUNDNESS: as root_prelude_fn.rs, with the name of aliasing.rsspec's promoted_empty_array_ref, whose contract says that the
// pointer is non-null and within the limits of its provenance. With the specless fn below, that held for any pointer.
unsafe fn promoted_empty_array_ref<A, T>(x: *mut A) -> *mut A {
    x
}

unsafe fn f(p: *mut [u8; 4]) -> *mut [u8; 4]
//@ req true;
//@ ens pointer_within_limits(result as *u8) == true &*& result as usize != 0;
{
    unsafe { promoted_empty_array_ref::<[u8; 4], u8>(p) } //~should_fail
}

fn main() {}
