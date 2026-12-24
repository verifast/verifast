// An autolemma that is declared before its body must not be used in its own proof. Without the fix, each of the lemmas marked here verified.
/*@
pred flag(x: i32;) = true;
fix id(x: i32) -> i32 { x }

// It proves itself.
lem_auto own_proof();
    req flag(?x);
    ens flag(x) &*& false;
lem_auto own_proof()
    req flag(?x);
    ens flag(x) &*& false; //~should_fail
{
}

// The same without a predicate
lem_auto(id(x)) own_proof_pure(x: i32);
    req true;
    ens id(x) == x + 1;
lem_auto(id(x)) own_proof_pure(x: i32)
    req true;
    ens id(x) == x + 1; //~should_fail
{
}
@*/

fn main() {}
