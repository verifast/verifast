// A trait implementation inside a module whose postcondition is weaker than the trait's is rejected.

mod digits {

    pub trait Digit {

        unsafe fn small_digit() -> u8;
        //@ req true;
        //@ ens result < 10; //~should_fail

    }

    pub struct Twelve;

    impl Digit for Twelve {

        unsafe fn small_digit() -> u8
        //@ req true;
        //@ ens result == 12;
        {
            12
        }

    }

}

fn main() {}
