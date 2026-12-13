// A safe required function of a trait can have an explicit spec if the trait
// is unsafe or is not exported from the crate. The explicit spec must satisfy
// the generated spec, the implementations in this crate are checked against
// it, and generic callers use it.

/// # Safety
///
/// `get` must return a value less than 10.
pub unsafe trait SmallNumber {
    fn get() -> u8;
    //@ req true;
    //@ ens result < 10;
}

pub struct Three;

unsafe impl SmallNumber for Three {
    fn get() -> u8
    //@ req true;
    //@ ens result < 10;
    {
        3
    }
}

pub unsafe fn get_small<T: SmallNumber>() -> u8
//@ req true;
//@ ens result < 10;
{
    T::get()
}

/*@

pred clamp_ready() = true;

@*/

trait Clamp {
    fn clamp(x: u8) -> u8;
    //@ req clamp_ready();
    //@ ens result < 100;
    //@ safety_proof { close clamp_ready(); call(); }
}

struct UpTo99;

impl Clamp for UpTo99 {
    fn clamp(x: u8) -> u8
    //@ req clamp_ready();
    //@ ens result < 100;
    {
        //@ open clamp_ready();
        if x < 100 { x } else { 99 }
    }
}

fn clamp_twice<C: Clamp>(x: u8, y: u8) -> u8 {
    //@ close clamp_ready();
    let a = C::clamp(x);
    //@ close clamp_ready();
    let b = C::clamp(y);
    //@ assert a < 100 && b < 100;
    a + b
}

fn main() {
    unsafe {
        get_small::<Three>();
    }
    clamp_twice::<UpTo99>(200, 7);
}
