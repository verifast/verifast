// An implementation of a local trait for a struct with type arguments is checked against the trait's specification.

mod digits {

    pub trait Digit {

        unsafe fn small_digit() -> u8;
        //@ req true;
        //@ ens result < 10;

    }

    pub struct Duo<T> {
        pub x: T,
    }

    impl Digit for Duo<u16> {

        unsafe fn small_digit() -> u8
        //@ req true;
        //@ ens result == 5;
        {
            5
        }

    }

}

struct Pair<T> {
    x: T,
}

impl digits::Digit for Pair<u8> {

    unsafe fn small_digit() -> u8
    //@ req true;
    //@ ens result == 3;
    {
        3
    }

}

unsafe fn get<T: digits::Digit>() -> u8
//@ req true;
//@ ens result < 10;
{
    T::small_digit()
}

fn main() {
    unsafe {
        let x = get::<Pair<u8>>();
        //@ assert x < 10;
        let y = <Pair<u8> as digits::Digit>::small_digit();
        //@ assert y == 3;
        let z = get::<digits::Duo<u16>>();
        //@ assert z < 10;
    }
}
