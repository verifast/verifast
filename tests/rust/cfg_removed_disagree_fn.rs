// As cfg_removed_disagree_mod.rs, for a block of a kept fn that the proc macro keeps although its `#[cfg(kani)]` removes
// it in the source. Must fail (run with `!`): fatal "VeriFast and rustc disagree".
extern crate strip_cfg;

#[strip_cfg::strip_cfg]
fn g() -> i32
//@ req true;
//@ ens true;
{
    #[cfg(kani)]
    {
        //@ assert false;
    }
    1
}

fn main() {
    let _ = g();
}
