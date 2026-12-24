// Ghost commands in the body of a macro_rules that follow `;`, `{` or `}` are accepted, also next to variables and
// repetitions of the macro. Each `close` is needed for the postcondition, so each ghost command is run.
/*@
pred P() = true;
pred Q() = true;
pred R() = true;
@*/

unsafe fn f(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 3 &*& P() &*& Q() &*& R();
{
    macro_rules! set {
        ($p:expr, $($v:expr),*) => {
            //@ close P();
            { $(*$p = $v;)* }
            //@ close Q();
            if true { *$p = *$p; }
            /*@ close R(); @*/
        };
    }
    set!(p, 1, 2, 3);
}

fn main() {}
