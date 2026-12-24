// A macro, called through a `!` that comes from a variable, writes `;` after a block only when a tag follows it. The
// block's value is then dropped with the tags and kept without them. Must fail (run with `!`).
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    macro_rules! n {
        ($b:tt $($t:tt)+) => { $b ; $($t)+ };
        ($b:tt) => { $b };
    }
    macro_rules! call { ($bang:tt) => {
        { n $bang { { 1u8 } //@ assert true;
        } }
    } }
    let v = call!(!);
    let _ = v;
    0
}

fn main() { let _ = f(); }
