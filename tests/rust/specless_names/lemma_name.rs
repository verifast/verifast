// SOUNDNESS: as root_prelude_fn.rs, with the name of the prelude's lemma `assume` (`ens b`). A call of the real fn must not
// be taken for a call of the lemma.
fn assume(_b: bool) {}

fn f()
//@ req true;
//@ ens false;
{
    assume(false); //~should_fail
}

fn main() {}
