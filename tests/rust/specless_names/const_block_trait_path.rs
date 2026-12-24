// As nested_fn_trait_path.rs, for a fn `m` in the block of a `const T`.
#![allow(non_upper_case_globals)]

trait T {
    unsafe fn m() -> i64;
    //@ req true;
    //@ ens result == 1;
}

const T: () = {
    fn m() -> i64 { //~should_fail
        5
    }
    pub fn g() -> i64
    //@ req true;
    //@ ens result == 1;
    {
        unsafe { m() }
    }
    ()
};

fn main() {}
