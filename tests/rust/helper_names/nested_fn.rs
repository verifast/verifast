// A fn with the name prefix of the preprocessor's helpers (VeriFast_, VF_) is not verified. This one, in the body of the fn
// `T`, has the def path `T::VF_m`, as the fn `VF_m` of the trait `T` does, and its call would get the trait fn's contract: the
// program exits with 5. VeriFast refuses the fn.
#![allow(non_snake_case)]

trait T {
    unsafe fn VF_m() -> i64;
    //@ req true;
    //@ ens result == 1;
}

fn T() -> i64
//@ req true;
//@ ens result == 1;
{
    fn VF_m() -> i64 { //~should_fail
        5
    }
    unsafe { VF_m() }
}

fn main() {
    let r = T();
    std::process::exit(r as i32);
}
