// `cfg!(overflow_checks)` is that of the build that is verified (-C overflow-checks, else -C debug-assertions).
// Run with -C overflow-checks=on, and with no flags (rustc's default build, -C debug-assertions follows opt-level 0):
// both builds have overflow checks, so f returns 1 and the claim is refused. See cfg_overflow_checks.rs.
#![feature(cfg_overflow_checks)]

fn f() -> u8
//@ req true;
//@ ens result == 0; //~should_fail
{
    if cfg!(overflow_checks) { return 1; }
    0
}

fn main() {}
