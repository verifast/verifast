// A ghost command in a macro body whose tag makes `wrap` take the rule that leaves the `if` as the block's tail (type
// i32); without the tag, the other rule adds `;` (type ()). As text, both print the same once a block-like statement
// right before a tag is taken as a statement. After type checking, `v` has a different type, and `W(v).k()` calls a
// different fn: W<i32>::k (1) with the tags, W<()>::k (0) without them. Must fail (run with `!`).
struct W<T>(T);
impl W<i32> {
    unsafe fn k(self) -> i32
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
impl W<()> {
    unsafe fn k(self) -> i32
    //@ req true;
    //@ ens result == 0;
    { 0 }
}
unsafe fn f(c: bool) -> i32
//@ req true;
//@ ens result == 1;
{
    macro_rules! wrap {
        ($a:tt $b:tt $c:tt $d:tt $e:tt crate $($t:tt)*) => { $a $b $c $d $e };
        ($a:tt $b:tt $c:tt $d:tt $e:tt) => { $a $b $c $d $e ; };
    }
    macro_rules! call { ($bang:tt) => {
        { wrap $bang { if c { 1i32 } else { 2i32 } //@ assert true;
        } }
    } }
    let v = call!(!);
    W(v).k()
}
fn main() { let _ = unsafe { f(true) }; }
