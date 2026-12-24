// On the normal exit of a requires/ensures loop or block, the loop's `ens` is assumed with `old_x` meaning the value of
// `x` at the start of the loop (iteration). That binding must win over any earlier binding named `old_x`: a ghost local
// the user calls `old_x`, or the `old_x` of an enclosing requires/ensures loop that also assigns `x`. Otherwise `ens` is
// assumed with the wrong value, possibly `false`, and the code after the loop is not checked.
//
// Each `never()` call below must be refused with "Cannot prove false" (its precondition is `false`). If the wrong
// `old_x` were used, the path after the loop would be vacuous and the call would verify.

unsafe fn never()
//@ req false;
//@ ens true;
{}

// A ghost local named `old_x`, declared after `x`.
unsafe fn ghost_named_old()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    //@ let old_x = 1;
    loop {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t) &*& old_x == 0;
        @*/
        x = 0;
        break;
    }
    never(); //~should_fail
}

// After the loop, `old_x` is the ghost local's (1) again: the loop's `old_x` (0) is for its `ens` only.
unsafe fn ghost_named_old_after()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    //@ let old_x = 1;
    loop {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t) &*& old_x == 0 &*& x == 2;
        @*/
        x = 2;
        break;
    }
    //@ assert old_x == 1 &*& x == 2;
}

// Nested requires/ensures loops that both assign `x`: on the second inner loop's exit, `old_x` is that loop's (1), not
// the outer loop's (0). (The first inner loop sets `x`; a plain assignment would move `x` to the front of the
// environment and hide the problem.)
unsafe fn nested_old(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    let mut i: u64 = 0;
    loop {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t);
        @*/
        if i >= n {
            break;
        }
        loop {
            /*@
            req thread_token(t);
            ens thread_token(t) &*& x == 1;
            @*/
            x = 1;
            if x == 1 {
                break;
            }
        }
        let mut j: u64 = 0;
        loop {
            /*@
            req thread_token(t) &*& x == 1 &*& j <= 3;
            ens thread_token(t) &*& x == 1 &*& old_x == 1;
            @*/
            if j >= 3 {
                break;
            }
            x = 1;
            j += 1;
        }
        never(); //~should_fail
        x = 0;
        i += 1;
    }
}

fn main() {}
