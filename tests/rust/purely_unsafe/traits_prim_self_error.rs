// An implementation of a local trait for a primitive type whose postcondition is weaker than the trait's is rejected.
// Before, such an implementation was verified only against its own specification while callers used the trait's,
// so `get::<u8>()` below "returned" a value less than 10.

trait Small {

    unsafe fn small() -> u8;
    //@ req true;
    //@ ens result < 10; //~should_fail

}

impl Small for u8 {

    unsafe fn small() -> u8
    //@ req true;
    //@ ens result == 12;
    {
        12
    }

}

unsafe fn get<T: Small>() -> u8
//@ req true;
//@ ens result < 10;
{
    T::small()
}

fn main() {
    unsafe {
        let x = get::<u8>();
        //@ assert x < 10;
    }
}
