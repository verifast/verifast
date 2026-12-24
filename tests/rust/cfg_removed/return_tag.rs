// A ghost command right after `return`: the tag was what was returned, so the call of g was dead code to VeriFast,
// but rustc calls g, whose precondition is false. Must fail (run with `!`).
unsafe fn g()
//@ req false;
//@ ens true;
{}

fn f()
//@ req true;
//@ ens true;
{
    unsafe {
        return //@ assert true;
            g();
    }
}

fn main() { f(); }
