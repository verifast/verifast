// The struct `S` declared in the body of the fn `X` is `X::S`, so its inherent fn `m` has the def path `X::S::m`, as the fn `m`
// of the trait `S` of the module `X` does. The call of the skipped specless fn must not get the trait fn's contract: the program
// exits with 5. Refused as two items with the same path: the trait and the struct are both `X::S`.
#![allow(non_snake_case)]

mod X {
    pub trait S {
        unsafe fn m() -> i64;
        //@ req true;
        //@ ens result == 1;
    }
}

fn X() -> i64
//@ req true;
//@ ens result == 1;
{
    struct S; //~should_fail
    impl S {
        fn m() -> i64 {
            5
        }
    }
    unsafe { S::m() }
}

fn main() {
    let r = X();
    std::process::exit(r as i32);
}
