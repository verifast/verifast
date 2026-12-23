// Run with -C overflow-checks=off: `cfg!(overflow_checks)` is false, so f returns 0 and the claim is refused.
#![feature(cfg_overflow_checks)]

fn f() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{
    if cfg!(overflow_checks) { return 1; }
    0
}

fn main() {}
