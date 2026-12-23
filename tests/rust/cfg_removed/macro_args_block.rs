// As macro_args_tt.rs, with a `$b:block` macro (real rustc: f returns 1). Must fail (run with `!`).
macro_rules! run {
    ($b:block) => { $b };
}

fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    run!({
        #[cfg(kani)]
        //@ assert true;
        { return 0; }
    });
    1
}

fn main() {
    let _ = f();
}
