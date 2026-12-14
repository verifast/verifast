// Trait implementations with generic parameters are not yet checked against the trait's specification, but they
// verify. An implementation for a struct with type arguments, but without generic parameters, is checked (see
// traits_struct_args.rs).

mod digits {

    pub trait Digit {

        unsafe fn small_digit() -> u8;
        //@ req true;
        //@ ens result < 10;

    }

    pub struct Wrap<T> {
        pub x: T,
    }

    impl<T> Digit for Wrap<T> {

        unsafe fn small_digit() -> u8
        //@ req true;
        //@ ens result == 7;
        {
            7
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

fn main() {}
