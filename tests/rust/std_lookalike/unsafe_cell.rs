// SOUNDNESS: VeriFast knows the items of the standard library by their paths, and takes `core::` for `std::`. This crate's own
// core::cell::UnsafeCell would get the rules for std's: `get` would be taken to return the cell's address, but the body returns
// address 8.

#![allow(dead_code)]

mod core { //~should_fail
    pub mod cell {
        pub struct UnsafeCell<T> { pub v: T }
        impl<T> UnsafeCell<T> {
            pub fn get(&self) -> *mut T { 8 as *mut T }
        }
    }
}
use self::core::cell::UnsafeCell;

unsafe fn set(c: *mut UnsafeCell<u8>)
//@ req *c |-> ?v &*& ref_origin(c) == c;
//@ ens *c |-> 1;
{
    let p = (*c).get();
    p.write(1);
}

pub unsafe fn go(c: *mut u8)
//@ req *c |-> ?v &*& ref_origin(c) == c;
//@ ens *c |-> 1;
{
    set(c as *mut UnsafeCell<u8>);
}

fn main() {}
