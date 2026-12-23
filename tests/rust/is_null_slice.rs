// `is_null` looks at the address only. A slice pointer with address 0 is null, whatever its length.

use std::ptr::{null_mut, slice_from_raw_parts_mut};

// Both are null, so this returns true.
fn two_lengths() -> bool
//@ req true;
//@ ens result == false; //~should_fail
//@ on_unwind_ens false;
{
    let p5: *mut [u8] = slice_from_raw_parts_mut(null_mut::<u8>(), 5);
    let p6: *mut [u8] = slice_from_raw_parts_mut(null_mut::<u8>(), 6);
    p5.is_null() && p6.is_null()
}

unsafe fn slice(p: *mut [u8])
//@ req p as usize == 0 &*& p as pointer != null_pointer;
//@ ens true;
//@ on_unwind_ens false;
{
    if p.is_null() {
        //@ assert false; //~should_fail
    }
}

// T can be a slice.
unsafe fn generic<T: ?Sized>(p: *mut T)
//@ req p as usize == 0 &*& p as pointer != null_pointer;
//@ ens true;
//@ on_unwind_ens false;
{
    if p.is_null() {
        //@ assert false; //~should_fail
    }
}

// Honest uses.

fn ok_null_slice() -> bool
//@ req true;
//@ ens result == true;
//@ on_unwind_ens false;
{
    let p: *mut [u8] = slice_from_raw_parts_mut(null_mut::<u8>(), 5);
    p.is_null()
}

unsafe fn ok_slice(p: *mut [u8]) -> bool
//@ req p as usize != 0;
//@ ens result == false;
//@ on_unwind_ens false;
{
    p.is_null()
}

unsafe fn ok_sized<T>(p: *mut T) -> bool
//@ req true;
//@ ens result == (p == 0);
//@ on_unwind_ens false;
{
    p.is_null()
}


// The same through the path form of the call.
unsafe fn slice_path_call(p: *mut [u8])
//@ req p as usize == 0 &*& p as pointer != null_pointer;
//@ ens true;
//@ on_unwind_ens false;
{
    if <*mut [u8]>::is_null(p) {
        //@ assert false; //~should_fail
    }
}

fn main() {}
