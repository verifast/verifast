// A local variable that has no value when a loop is entered (`let x: i32;`) and that the loop may assign must not be
// bound by an assertion, by a pattern or by an equality, in the body or after the loop (see ../loop_unbound_pattern.c).
// Before, each must-fail case below verified (master too).
#![allow(dead_code)]
#![allow(unused_variables)]
#![allow(unused_assignments)]

//@ pred pv(v: i32) = true;

unsafe fn never()
//@ req false;
//@ ens true;
{}

// req/ens loop, after the loop: x == 5 at run time.
unsafe fn spec_after()
//@ req true;
//@ ens true;
{
    let x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 1; ens i == 1; @*/
        if i >= 1 { x = 5; break; }
        i = i + 1;
    }
    //@ close pv(7);
    //@ assert pv(x); //~should_fail
    //@ open pv(_);
    if x != 7 { never(); }
}

// req/ens loop, in the body: in the second pass, x == 5 at run time.
unsafe fn spec_body()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 2; ens i == 2; @*/
        if i >= 2 { break; }
        if i == 1 {
            //@ close pv(7);
            //@ assert pv(x); //~should_fail
            //@ open pv(_);
            //@ assert x == 7;
        }
        x = 5;
        i = i + 1;
    }
}

// Invariant loop, in the body.
unsafe fn inv_body()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        //@ inv 0 <= i &*& i <= 2;
        if i >= 2 { break; }
        if i == 1 {
            //@ close pv(7);
            //@ assert pv(x); //~should_fail
            //@ open pv(_);
            //@ assert x == 7;
        }
        x = 5;
        i = i + 1;
    }
}

// Invariant loop, after the loop (left in a pass that did not assign x).
unsafe fn inv_after()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        //@ inv 0 <= i &*& i <= 1;
        if i >= 1 { break; }
        x = 5;
        i = i + 1;
    }
    //@ close pv(7);
    //@ assert pv(x); //~should_fail
    //@ open pv(_);
    //@ assert x == 7;
}

// In ghost code, `x` names the first variable called x in the function, even where a later `let x` shadows it in the
// program, so here the pattern would bind the loop's x (5 at run time), and the read after the block is of that x.
unsafe fn shadowed_after()
//@ req true;
//@ ens true;
{
    let x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 1; ens i == 1; @*/
        if i >= 1 { x = 5; break; }
        i = i + 1;
    }
    {
        let x: i32;
        //@ close pv(3);
        //@ assert pv(x); //~should_fail
        //@ open pv(_);
        x = 3;
    }
    if x != 3 { never(); }
}

// Once the variable is assigned in the pass, a pattern matches it as usual; a variable declared after the loop may be
// bound by a pattern before it is assigned.
unsafe fn assigned_then_matched()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 2; ens i == 2; @*/
        if i >= 2 { break; }
        x = 5;
        //@ close pv(5);
        //@ assert pv(x);
        //@ open pv(_);
        i = i + 1;
    }
    let z: i32;
    //@ close pv(4);
    //@ assert pv(z);
    //@ open pv(_);
    z = 4;
}

// A pattern in an assertion of another scope binds a variable of that scope, not the function's variable of the same
// name: closing a precise predicate whose output parameter is named x, with the output left open, binds the
// predicate's x while its body is consumed (see ../loop_unbound_pattern.c).
//@ pred pq(p: *mut i32; x: i32) = *p |-> x;

unsafe fn other_scope_same_name(p: *mut i32)
//@ req *p |-> 3;
//@ ens *p |-> 3;
{
    let mut i: i32 = 0;
    loop {
        //@ inv *p |-> 3 &*& 0 <= i &*& i <= 1;
        if i >= 1 { break; }
        let x = i + 1;
        i = x;
    }
    //@ close pq(p, _);
    //@ open pq(p, _);
    let y: i32;
    let mut j: i32 = 0;
    loop {
        /*@ req *p |-> 3 &*& 0 <= j &*& j <= 1; ens *p |-> 3 &*& j == 1; @*/
        if j >= 1 { y = 5; break; }
        //@ close pq(p, _);
        //@ open pq(p, _);
        j = j + 1;
    }
    //@ close pq(p, _);
    //@ open pq(p, _);
}

// After such an assertion, the function's x still may not be bound by a pattern.
unsafe fn other_scope_then_own(p: *mut i32)
//@ req *p |-> 3;
//@ ens *p |-> 3;
{
    let x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 1; ens i == 1; @*/
        if i >= 1 { x = 5; break; }
        i = i + 1;
    }
    //@ close pq(p, _);
    //@ open pq(p, _);
    //@ close pv(7);
    //@ assert pv(x); //~should_fail
    //@ open pv(_);
    if x != 7 { never(); }
}

unsafe fn need7(v: i32)
//@ req v == 7;
//@ ens true;
{}

// An equality may not bind such a variable either. req/ens loop, after the loop (left in a pass that did not assign x).
unsafe fn eq_spec_after()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 1; ens i == 1; @*/
        if i >= 1 { break; }
        x = 5;
        i = i + 1;
    }
    //@ assert true &*& x == 7; //~should_fail
    //@ assert x == 7;
}

// req/ens loop, after the loop, left right after assigning x: x is 5 there.
unsafe fn eq_spec_after_assigned()
//@ req true;
//@ ens true;
{
    let x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 1; ens i == 1; @*/
        if i >= 1 { x = 5; break; }
        i = i + 1;
    }
    //@ assert true &*& x == 7; //~should_fail
    need7(x);
}

// Invariant loop, in the body, second pass.
unsafe fn eq_inv_body()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        //@ inv 0 <= i &*& i <= 2;
        if i >= 2 { break; }
        if i == 1 {
            //@ assert true &*& x == 7; //~should_fail
            //@ assert x == 7;
        }
        x = 5;
        i = i + 1;
    }
}

// Once the variable is assigned in the pass, an equality is checked as usual.
unsafe fn eq_assigned()
//@ req true;
//@ ens true;
{
    let mut x: i32;
    let mut i: i32 = 0;
    loop {
        /*@ req 0 <= i &*& i <= 2; ens i == 2; @*/
        if i >= 2 { break; }
        x = 5;
        //@ assert true &*& x == 5;
        let y = x;
        //@ assert y == 5;
        i = i + 1;
    }
}

fn main() {}
