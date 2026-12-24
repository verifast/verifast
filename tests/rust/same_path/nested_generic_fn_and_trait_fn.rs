// The fn m of the trait T and the fn m in the block of the const T are both T::m. A call of the second, with the type argument S,
// was taken for a call of the trait fn for S, and got the contract of S's impl (`result == 1`), while the fn returns 5.
#![allow(dead_code)]
#![allow(non_upper_case_globals)]
trait T {
    fn m() -> i64;
}

struct S;

impl T for S {
    fn m() -> i64
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

pub struct Y;

const T: () = {
    fn m<X>() -> i64 //~should_fail
    //@ req true;
    //@ ens result == 5;
    { 5 }

    impl Y {
        pub fn get() -> i64
        //@ req true;
        //@ ens result == 1;
        { m::<S>() }
    }
    ()
};

fn main() {
    std::process::exit(Y::get() as i32);
}
