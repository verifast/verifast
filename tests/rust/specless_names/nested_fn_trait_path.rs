// A fn `m` in the body of the fn `T` has the def path `T::m`, as the fn `m` of the trait `T` does. The call of the skipped
// specless fn must not get the trait fn's contract: the program exits with 5.
#![allow(non_snake_case)]

trait T {
    unsafe fn m() -> i64;
    //@ req true;
    //@ ens result == 1;
}

fn T() -> i64
//@ req true;
//@ ens result == 1;
{
    fn m() -> i64 {
        5
    }
    unsafe { m() } //~should_fail
}

fn main() {
    let r = T();
    std::process::exit(r as i32);
}
