// A ghost command between an attribute and its code inside an item that an attribute macro (cfg_removed/strip_cfg.rs)
// takes: refused by the tokens, whatever the macro does ("Ghost commands are not supported between an attribute and the
// code that it is for"). Must fail (run with `!`).
extern crate strip_cfg;

#[strip_cfg::strip_cfg]
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    #[cfg(kani)]
    //@ assert true;
    {
        return 0;
    }
    1
}

fn main() {
    let _ = f();
}
