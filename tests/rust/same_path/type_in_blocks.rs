// Two structs in two blocks of one fn have the same path.
#![allow(dead_code)]
unsafe fn blocks() -> bool
//@ req true;
//@ ens result == true;
{
    let m = { struct S { x: u8 } std::mem::size_of::<S>() };
    let n = {
        struct S { x: u64 } //~should_fail
        std::mem::size_of::<S>()
    };
    m == n
}

fn main() {
    unsafe { if !blocks() { *(8 as *mut u8) = 1; } }
}
