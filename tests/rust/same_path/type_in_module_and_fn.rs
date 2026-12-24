// VeriFast knows an item by its path. The struct S in the module f and the union S in the fn f have the same one.
#![allow(dead_code)]
pub mod f {
    pub struct S { pub x: u8 }
}

pub unsafe fn f() -> bool
//@ req true;
//@ ens result == true;
{
    union S { x: u64 } //~should_fail
    let m = std::mem::size_of::<S>();
    let n = std::mem::size_of::<crate::f::S>();
    m == n
}

fn main() {
    unsafe { if !f() { *(8 as *mut u8) = 1; } }
}
