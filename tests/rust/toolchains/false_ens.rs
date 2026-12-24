// This file is in a directory named `toolchains`, but it is not a file of the Rust library sources, so its specs must be
// read: the false postcondition must be reported.

fn f() -> i32
//@ req true;
//@ ens result == 1; //~should_fail
{
    0
}

fn main() {
    let _ = f();
}
