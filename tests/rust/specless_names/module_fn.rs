// A specless fn in a module, with the name of a fn of the prelude: its path is not that name, so a call was not taken for that
// fn, and was refused as a call of an unknown function. It is now refused as a use of a skipped fn.
mod m {
    pub unsafe fn reborrow_ref_mut_implicit<T>(_x: *mut T) -> *mut T {
        std::ptr::null_mut()
    }
}

unsafe fn f(p: *mut u8) -> *mut u8
//@ req true;
//@ ens result == p;
{
    unsafe { m::reborrow_ref_mut_implicit::<u8>(p) } //~should_fail
}

fn main() {}
