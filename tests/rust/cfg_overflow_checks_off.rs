// `cfg(overflow_checks)` and `cfg!(overflow_checks)` are false in a build without overflow checks. Run with
// -C overflow-checks=off, and with -C debug-assertions=off: both pass. See cfg_overflow_checks_on.rs and
// cfg_overflow_checks_off_refused.rs.
#![feature(cfg_overflow_checks)]

#[cfg(overflow_checks)]
compile_error!("cfg(overflow_checks) is set in a build without overflow checks");

fn f() -> u8
//@ req true;
//@ ens result == 0;
{
    if cfg!(overflow_checks) { 1 } else { 0 }
}

fn main() {}
