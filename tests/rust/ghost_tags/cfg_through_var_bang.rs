// A macro call whose `!` comes from a variable, and whose macro puts `#[cfg(kani)]` in front of its arguments: with the
// tag, the attribute is that of the tag, so the block that rustc removes was verified (`ens result == 0` passed, while
// f() is 1). Must fail (run with `!`).
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    macro_rules! wrap { ($($t:tt)*) => { #[cfg(kani)] $($t)* } }
    macro_rules! call { ($bang:tt) => {
        wrap $bang { //@ assert true;
            { return 0; }
        }
    } }
    call!(!);
    1
}

fn main() { let _ = f(); }
