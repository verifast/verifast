// As macro_rules_rep_attr.rs, with the attribute passed as two tts, `#` and `[cfg(kani)]`. Must fail (run with `!`).
macro_rules! m { ($h:tt $a:tt) => {
    fn f() -> i32
    //@ req true;
    //@ ens result == 0;
    {
        $h $a //@ assert true;
        { return 0; }
        1
    }
} }
m!(# [cfg(kani)]);
fn main() { let _ = f(); }
