#![feature(specialization)]
#![allow(incomplete_features)]

pub struct Wrapper<T>(pub T);

trait Spec {
    fn run(self) -> i32;
}

impl<T> Spec for Wrapper<T> {
    default fn run(self) -> i32 {
        0
    }
}

impl<T: Copy> Spec for Wrapper<T> {
    fn run(self) -> i32
    //@ req true;
    //@ ens true;
    {
        let f = |v: i32| {
            //@ assert true;
            v + 1
        };
        f(10)
    }
}
