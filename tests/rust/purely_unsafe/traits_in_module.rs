// A trait implementation inside a module is checked against the trait's specification once.

mod digits {

    pub trait Digit {

        unsafe fn small_digit() -> u8;
        //@ req true;
        //@ ens result < 10;

    }

    pub struct Seven;

    impl Digit for Seven {

        unsafe fn small_digit() -> u8
        //@ req true;
        //@ ens result == 7;
        {
            7
        }

    }

}

fn main() {}
