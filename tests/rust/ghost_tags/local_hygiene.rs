// A ghost command in a macro body whose tag makes `pick` call `m1!()` instead of `m2!()`. Both expand to the same text
// `x`, with the same hygiene marks, but each `x` is the local in scope where its macro is defined: 1 with the tags, 0
// without them (what rustc compiles). Must fail (run with `!`).
fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    let x = 1;
    macro_rules! m1 { () => { x } }
    let x = 0;
    macro_rules! m2 { () => { x } }
    macro_rules! pick {
        (crate :: $($t:tt)*) => { m1!() };
        ($($t:tt)*) => { m2!() };
    }
    macro_rules! call { ($bang:tt) => {
        pick $bang { //@ assert true;
        }
    } }
    call!(!)
}

fn main() { let _ = f(); }
