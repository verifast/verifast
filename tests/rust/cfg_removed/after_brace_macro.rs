// See cfg_removed_ghost_after_refused.rs: after a removed macro call with braces.
macro_rules! nothing {
    () => {};
}

fn main() {
    #[cfg(kani)] nothing! {}
    /*@ assert false; @*/ //~should_fail
}
