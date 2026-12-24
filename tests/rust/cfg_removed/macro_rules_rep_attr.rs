// In the body of a macro_rules, an attribute can come in through a variable and reach a ghost command tag:
// `$(#[$a])*` is not seen as an attribute right before the tag. After expansion, `#[cfg(kani)]` was that of the tag,
// and the block that rustc removes was verified, so `ens result == 0` passed while f() is 1. The tag does not follow
// `;`, `{` or `}`, so it is refused. Must fail (run with `!`).
macro_rules! m { ($(#[$a:meta])* $b:block) => {
    fn f() -> i32
    //@ req true;
    //@ ens result == 0;
    {
        $(#[$a])* //@ assert true;
        $b
        1
    }
} }
m!(#[cfg(kani)] { return 0; });
fn main() { let _ = f(); }
