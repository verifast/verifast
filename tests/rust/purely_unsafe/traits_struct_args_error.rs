// An implementation of a local trait for a struct with type arguments whose postcondition is weaker than the trait's
// is rejected. Before, such an implementation was verified only against its own specification while callers used the
// trait's, so `get::<Pair<u8>>()` below "returned" a value less than 10.

trait Digit {

    unsafe fn small_digit() -> u8;
    //@ req true;
    //@ ens result < 10; //~should_fail

}

struct Pair<T> {
    x: T,
}

impl Digit for Pair<u8> {

    unsafe fn small_digit() -> u8
    //@ req true;
    //@ ens result == 12;
    {
        12
    }

}

unsafe fn get<T: Digit>() -> u8
//@ req true;
//@ ens result < 10;
{
    T::small_digit()
}

fn main() {
    unsafe {
        let x = get::<Pair<u8>>();
        //@ assert x < 10;
    }
}
