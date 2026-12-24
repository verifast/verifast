// The fn `one` of the crate dep, which has no spec, got the spec of the fn `one` in this crate's module dep: both are dep::one.
mod dep {
    pub fn one() -> u8 //~should_fail
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

fn main() {
    crate::dep::one();
    let x = ::dep::one();
    if x != 1 { unsafe { *(8 as *mut u8) = 1; } }
}
