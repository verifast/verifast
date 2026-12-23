// See cfg_removed_ghost_after_refused.rs: after a removed `if`.
fn main() {
    let c = true;
    #[cfg(kani)] if c { let _y = 1; }
    /*@ assert false; @*/ //~should_fail
}
