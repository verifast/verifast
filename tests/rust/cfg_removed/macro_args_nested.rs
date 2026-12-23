// As macro_args_tt.rs, in the arguments of a macro call in the arguments of another (real rustc: f returns 1). Must
// fail (run with `!`).
macro_rules! outer {
    ($($t:tt)*) => { $($t)* };
}
macro_rules! inner {
    ($($t:tt)*) => { $($t)* };
}

fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    outer! {
        inner! {
            #[cfg(kani)]
            //@ assert true;
            { return 0; }
        }
    }
    1
}

fn main() {
    let _ = f();
}
