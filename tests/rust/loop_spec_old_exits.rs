// A requires/ensures loop's `old_x` must not be seen outside it (see ../loop_spec_old_exits.c). It is not seen after the
// loop (here: by an enclosing loop's `ens` at its back edge), nor at the loop's own back edge, where the next pass's `req`
// is checked; and `ens` means the values at the start of the pass even if ghost code assigns `old_x`.
// Before, each must-fail case below verified though it is wrong.

#![allow(dead_code)]

unsafe fn never()
//@ req false;
//@ ens true;
{}

// The inner loop assigns `x`, so it has its own `old_x`. After it, `old_x` in the outer `ens` is x at the start of the
// OUTER pass. Each outer pass adds 1 to x, so the outer `ens x == old_x` is false.
unsafe fn nested_inner_old_outlives(n: usize)
//@ req thread_token(?t) &*& n <= 100;
//@ ens thread_token(t);
{
    let mut x: usize = 0;
    let mut o: usize = 0;
    while o < n {
        /*@ req thread_token(t) &*& o <= n &*& x <= o; ens thread_token(t) &*& x == old_x; @*/ //~should_fail
        x = x + 1;
        let mut j: usize = 0;
        loop {
            /*@ req j <= 1; ens x == old_x; @*/
            if j >= 1 { break; }
            x = x + 0;
            j = j + 1;
        }
        o = o + 1;
    }
    if x != 0 {
        never();
    }
}

// The inner loop's `req` names the OUTER loop's `old_x` (0): x <= 1 is false on the third inner pass.
unsafe fn back_edge_outer_old()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    let mut o: u64 = 0;
    while o < 1 {
        /*@ req thread_token(t) &*& o <= 1 &*& x == 0; ens thread_token(t); @*/
        loop {
            /*@ req x <= old_x + 1 &*& x <= 10; ens true; @*/ //~should_fail
            if x >= 10 { break; }
            if x == 2 {
                never();
            }
            x = x + 1;
        }
        o = o + 1;
    }
}

// The same with a ghost local named `old_x`.
unsafe fn back_edge_ghost_local()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    //@ let old_x = 0;
    loop {
        /*@ req thread_token(t) &*& x <= old_x + 1 &*& x <= 10; ens thread_token(t); @*/ //~should_fail
        if x >= 10 { break; }
        if x == 2 {
            never();
        }
        x = x + 1;
    }
}

/*@
// A lemma's requires/ensures loop whose body assigns `old_x`: inside the loop the name is the loop's own (x at the start of
// the pass), so the loop is refused. Before, this lemma verified and proved `false` (each pass adds 1 to x, so
// `ens x == old_x` is false).
lem assign_old_in_lemma()
    req true;
    ens false;
{
    let x = 0;
    while x < 1 //~should_fail
        req 0 <= x &*& x <= 1;
        ens x == old_x;
        decreases 1 - x;
    {
        x = x + 1;
        old_x = x;
    }
    assume(false);
}

// A ghost local named old_x that the body assigns. Inside the loop the name is
// the loop's own, so the loop is refused. Before, the assignment's binding and the loop's own were confused: this lemma
// verified `ens result == 2`, and run, it returns 1000; and a false req at the back edge verified.
lem ghost_local_assigned_exit() -> i32
    req true;
    ens result == 2;
{
    let x = 0;
    let old_x = 0;
    while x < 2 //~should_fail
        req 0 <= x &*& x <= 2;
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = 1000;
    }
    return old_x;
}

lem ghost_local_assigned_back_edge()
    req true;
    ens true;
{
    let x = 0;
    let old_x = -1;
    while x < 2 //~should_fail
        req old_x == x - 1 &*& 0 <= x &*& x <= 2;
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = 1000;
    }
}

// `old_x = old_x;` reads the loop's own old_x (x at the start of the pass) and wrote the ghost local, which at run time
// stays -1: the lemma verified `ens result == 1` and returns -1.
lem read_own_write_local() -> i32
    req true;
    ens result == 1;
{
    let x = 0;
    let old_x = -1;
    while x < 2 //~should_fail
        req 0 <= x &*& x <= 2 &*& (x == 0 || old_x == x - 1);
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = old_x;
    }
    return old_x;
}

pred pv(v: i32) = true;

// `req` may not bind a pattern variable named old_x when the loop assigns x: in `ens`, old_x would mean the loop's own
// old_x where it is checked (at the end of the pass) but the pattern variable's value (here 5) where it is assumed (after
// the loop). Such a pattern variable is refused. Before, this lemma verified and proved `false` (master too).
lem pattern_variable_old_in_lemma()
    req true;
    ens false;
{
    let x = 0;
    close pv(5);
    while x < 3
        req pv(?old_x) &*& 0 <= x &*& x <= 3; //~should_fail
        ens pv(_) &*& x == 3 &*& old_x <= 3;
        decreases 3 - x;
    {
        x = x + 1;
    }
    open pv(_);
}

// A pattern variable with another name is fine.
lem pattern_variable_other_name_in_lemma()
    req true;
    ens true;
{
    let x = 0;
    close pv(5);
    while x < 3
        req pv(?v) &*& 0 <= x &*& x <= 3;
        ens pv(v) &*& x == 3 &*& old_x <= 3;
        decreases 3 - x;
    {
        x = x + 1;
    }
    open pv(_);
}
@*/

// The same in real code: before, never() was reached at run time (master too).
unsafe fn pattern_variable_old()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: i32 = 0;
    //@ close pv(5);
    loop {
        /*@ req thread_token(t) &*& pv(?old_x) &*& 0 <= x &*& x <= 3; ens thread_token(t) &*& pv(_) &*& x == 3 &*& old_x <= 3; @*/ //~should_fail
        if x >= 3 { break; }
        x = x + 1;
    }
    never();
    //@ open pv(_);
}

unsafe fn pattern_variable_other_name()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: i32 = 0;
    //@ close pv(5);
    loop {
        /*@ req thread_token(t) &*& pv(?v) &*& 0 <= x &*& x <= 3; ens thread_token(t) &*& pv(v) &*& x == 3 &*& old_x <= 3; @*/
        if x >= 3 { break; }
        x = x + 1;
    }
    //@ open pv(_);
}

// A binding named old_x made after x (here a ghost local) must not hide the loop's own old_x where `ens` is assumed after
// the loop: `ens` is checked with the loop's own old_x (x at the start of the pass, at most 3), so it must be assumed with
// it too. Before, `old_x <= 3 || y == 7` was assumed about the ghost local (100), and never() was reached at run time with
// y == 0 (master too).
unsafe fn ghost_local_after_x()
//@ req true;
//@ ens true;
{
    let mut x: i32 = 0;
    let mut y: i32 = 0;
    //@ let old_x = 100;
    loop {
        /*@ req 0 <= x &*& x <= 3; ens old_x <= 3 || y == 7; @*/
        if x >= 3 { break; }
        x = x + 1;
        y = y + 0;
    }
    if y != 7 { never(); } //~should_fail
}

/*@
// The same in a lemma: before, it verified and proved `false` (master too).
lem ghost_local_after_x_in_lemma()
    req true;
    ens false; //~should_fail
{
    let x = 0;
    let old_x = 100;
    while x < 3
        req 0 <= x &*& x <= 3;
        ens old_x <= 3;
        decreases 3 - x;
    {
        x = x + 1;
    }
}
@*/

fn main() {}
