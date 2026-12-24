// A ghost command in the arguments of a macro, with no attribute: refused too, as the macro may do anything with the
// tokens (here it drops them, and `assert false` passed). Must fail (run with `!`).
macro_rules! drop_all {
    ($($t:tt)*) => {};
}

fn main() {
    drop_all! {
        //@ assert false;
    }
}
