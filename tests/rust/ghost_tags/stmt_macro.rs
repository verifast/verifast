// Ghost commands at the top of the body of a rule of a macro that is used as a statement (with `;` and with braces,
// next to a repetition, and as the whole body), and in a block of such a body. Each `close` is needed for the
// postcondition, so each ghost command is run.
/*@
pred P() = true;
pred Q() = true;
pred R() = true;
@*/
unsafe fn f(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 2 &*& P() &*& Q() &*& R();
{
    macro_rules! set {
        ($($v:expr),*) => {
            //@ close P();
            $( *p = $v; )*
            if true { //@ close Q();
            }
        };
    }
    macro_rules! close_r { () => { /*@ close R(); @*/ } }
    set!(1, 2);
    close_r! {}
}

fn main() {}
