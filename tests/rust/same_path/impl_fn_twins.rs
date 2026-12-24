// With specialization, the fns m of the two impls of Tr for W<T> have one path, <W<T> as Tr>::m. A call of one could get the
// contract of the other, so such fns are accepted only without specs, under -skip_specless_fns (as in safe_abstraction/vec).
#![allow(dead_code, incomplete_features)]
#![feature(specialization)]
trait Tr {
    fn m(&self) -> i32;
}

struct W<T>(T);

impl<T> Tr for W<T> {
    default fn m(&self) -> i32 {
        1
    }
}

impl<T: Copy> Tr for W<T> {
    fn m(&self) -> i32 //~should_fail
    //@ req true;
    //@ ens result == 2;
    {
        2
    }
}

fn main() {}
