// The proc macro (cfg_removed/strip_cfg.rs) drops the `#[cfg(kani)]` of f, so rustc compiles f although the source says
// it is removed. VeriFast must not drop f's annotations: it refuses with a fatal error ("VeriFast and rustc disagree on
// whether `#[cfg]` removes this code"). Must fail (run with `!`). See cfg_removed_ghost.rs.
extern crate strip_cfg;

#[strip_cfg::strip_cfg]
mod m {
    #[cfg(kani)]
    pub fn f() -> i32
    //@ req true;
    //@ ens true;
    {
        //@ assert false;
        1
    }
}

fn main() {
    let _ = m::f();
}
