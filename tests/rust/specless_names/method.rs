// As module_fn.rs, for a specless method.
struct S;

impl S {
    unsafe fn reborrow_ref_mut_implicit<T>(_x: *mut T) -> *mut T {
        std::ptr::null_mut()
    }
}

unsafe fn g(p: *mut u8) -> *mut u8
//@ req true;
//@ ens result == p;
{
    unsafe { S::reborrow_ref_mut_implicit::<u8>(p) } //~should_fail
}

fn main() {}
