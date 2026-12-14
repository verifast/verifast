// An implementation of a trait method that takes `self` whose postcondition is weaker than the trait's is rejected.

trait Digit {

    unsafe fn small_digit(&self) -> u8;
    //@ req true;
    //@ ens result < 10; //~should_fail

}

struct Twelve;

impl Digit for Twelve {

    unsafe fn small_digit(&self) -> u8
    //@ req true;
    //@ ens result == 12;
    {
        12
    }

}

fn main() {}
