// As inherent_fn_trait_path.rs, for a struct `S` declared in the block of a `const X`.
#![allow(non_upper_case_globals)]

mod X {
    pub trait S {
        unsafe fn m() -> i64;
        //@ req true;
        //@ ens result == 1;
    }
}

const X: () = {
    struct S;
    impl S {
        fn m() -> i64 {
            5
        }
    }
    impl Y {
        pub fn get() -> i64
        //@ req true;
        //@ ens result == 1;
        {
            unsafe { S::m() } //~should_fail
        }
    }
    ()
};

pub struct Y;

fn main() {
    std::process::exit(Y::get() as i32);
}
