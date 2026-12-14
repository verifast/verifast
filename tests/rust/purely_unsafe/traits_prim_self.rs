// An implementation of a local trait for a primitive type is checked against the trait's specification.

trait Small {

    unsafe fn small() -> u8;
    //@ req true;
    //@ ens result < 10;

    unsafe fn small_of(&self) -> u8;
    //@ req true;
    //@ ens result < 10;

}

impl Small for u8 {

    unsafe fn small() -> u8
    //@ req true;
    //@ ens result == 7;
    {
        7
    }

    unsafe fn small_of(&self) -> u8
    //@ req true;
    //@ ens result < 10;
    {
        3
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
        let y = <u8 as Small>::small();
        //@ assert y == 7;
    }
}
