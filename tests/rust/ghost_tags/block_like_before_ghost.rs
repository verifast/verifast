// A block-like statement (an `if`, a loop, a block) right before a ghost command at the end of a block, and before the
// closing tag of a block of ghost declarations. With the tag, it is a statement; without it, the block's tail.
fn f(c: bool) -> i32
//@ req true;
//@ ens result == 1;
{
    let mut x = 0;
    if c { x = 1; } else { x = 1; }
    //@ assert x == 1;
    let v = { while false { } //@ assert x == 1;
    };
    {
        /*@
        lem foo()
            req true;
            ens true;
        {}
        @*/
        //@ foo();
        if c { x = 1; } else { x = 1; }
    }
    x
}

fn main() { let _ = f(true); }
