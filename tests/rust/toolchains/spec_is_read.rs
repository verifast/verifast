// This file is in a directory named `toolchains`, but it is not a file of the Rust library sources, so its specs must be
// read. This verifies only if they are: without f's precondition, `x + 1` can overflow.

unsafe fn f(x: i32) -> i32
//@ req x < 100;
//@ ens result == x + 1;
{
    x + 1
}

fn main() {
    let _ = unsafe { f(1) };
}
