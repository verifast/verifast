// A ghost command in the matcher of a macro_rules whose name comes from a variable (`macro_rules! $name`): the tag
// made rustc-verifast take the other rule, so VeriFast verified a program that does not write through `p`, while rustc's
// does. The tags must change nothing but themselves after expansion. Must fail (run with `!`).
fn f(p: *mut i32) -> i32
//@ req true;
//@ ens true;
{
    macro_rules! def { ($name:ident) => {
        macro_rules! $name {
            ({ //@ assert true;
            }) => { unsafe { *p = 1; 0 } };
            ($t:tt) => { 1 };
        }
    } }
    def!(m);
    m!({})
}

fn main() { let _ = f(std::ptr::null_mut()); }
