// `cfg(overflow_checks)` and `cfg!(overflow_checks)` are true in a build with overflow checks. Run with
// -C overflow-checks=on, and with no flags (rustc's default build: -C debug-assertions follows opt-level 0): both pass.
// See cfg_overflow_checks_off.rs and cfg_overflow_checks_refused.rs.
#![feature(cfg_overflow_checks)]

#[cfg(not(overflow_checks))]
compile_error!("cfg(overflow_checks) is missing in a build with overflow checks");

fn f() -> u8
//@ req true;
//@ ens result == 1;
{
    if cfg!(overflow_checks) { 1 } else { 0 }
}

fn main() {}
