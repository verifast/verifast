// The implementation of a trait method that takes `self` is checked against the trait's specification.

trait Digit {

    unsafe fn small_digit(&self) -> u8;
    //@ req true;
    //@ ens result < 10;

    unsafe fn digit_plus(&self, x: u8) -> u8;
    //@ req x < 100;
    //@ ens result < 110;

}

struct Seven;

impl Digit for Seven {

    unsafe fn small_digit(&self) -> u8
    //@ req true;
    //@ ens result == 7;
    {
        7
    }

    unsafe fn digit_plus(&self, x: u8) -> u8
    //@ req x < 100;
    //@ ens result == x + 7;
    {
        x + 7
    }

}

unsafe fn digit_of<T: Digit>(d: &T) -> u8
//@ req true;
//@ ens result < 10;
{
    d.small_digit()
}

fn main() {
    unsafe {
        let s = Seven;
        let d = s.small_digit();
        //@ assert d == 7;
        let e = s.digit_plus(42);
        //@ assert e == 49;
        let f = digit_of(&s);
        //@ assert f < 10;
    }
}
