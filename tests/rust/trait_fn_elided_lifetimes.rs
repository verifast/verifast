// Required functions of a trait whose parameter types have elided lifetimes.

trait Digit {
    fn digit(&self) -> u8;

    unsafe fn small_digit(&self) -> u8;
    //@ req true;
    //@ ens result < 10;
}

unsafe fn small_digit_of<T: Digit>(x: &T) -> u8
//@ req true;
//@ ens result < 10;
{
    x.small_digit()
}

fn main() {}
