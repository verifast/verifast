// A loop modifies every variable its body assigns, including a struct-valued ghost local whose FIELD it assigns
// (`s.a = 5`, an assignment to `Select (Var s, a)`) and an assignment nested in a struct literal (`S { a: x = 5 }`).
// Before, such a variable was not treated as modified: it kept its value from before the loop in every pass and after it,
// so each must-fail case below verified (two lemmas proved `false`, and in `field_write_reached` a path that is reached
// at run time was not looked at).

#![allow(dead_code)]

unsafe fn never()
//@ req false;
//@ ens true;
{}

struct S { a: i32 }

/*@
// A ghost struct field written in a plain invariant loop.
lem field_write_proves_false()
    req true;
    ens false; //~should_fail
{
    let i = 0;
    let s = S { a: 0 };
    while i < 1
        inv 0 <= i &*& i <= 1 &*& (i == 0 && s.a == 0 || i == 1 && s.a == 5);
        decreases 1 - i;
    {
        s.a = 5;
        i = i + 1;
    }
}

// An assignment inside a struct literal, in a requires/ensures loop.
lem struct_literal_proves_false()
    req true;
    ens false; //~should_fail
{
    let i = 0;
    let x = 0;
    while i < 1
        req 0 <= i &*& i <= 1 &*& (i == 0 && x == 0 || i == 1 && x == 5);
        ens x == 5;
        decreases 1 - i;
    {
        let s = S { a: x = 5 };
        i = i + 1;
    }
}

// The same field write where the invariant says what the loop does: it verifies.
lem field_write_ok()
    req true;
    ens true;
{
    let i = 0;
    let s = S { a: 0 };
    while i < 1
        inv 0 <= i &*& i <= 1 &*& (i == 0 && s.a == 0 || i == 1 && s.a == 5);
        decreases 1 - i;
    {
        s.a = 5;
        i = i + 1;
    }
    assert s.a == 5;
}
@*/

// A ghost struct field written in a real fn's requires/ensures loop: the `req` says g.a == i, so with g treated as
// unchanged every pass had i == 0, and the path at i == 2 (reached at run time) was not looked at.
unsafe fn field_write_reached()
//@ req true;
//@ ens true;
{
    //@ let g = S { a: 0 };
    let mut i: u8 = 0;
    loop {
        /*@ req g.a == i && i <= 3; ens true; @*/
        if i >= 3 { break; }
        if i == 2 {
            //@ assert false; //~should_fail
        }
        //@ g.a = g.a + 1;
        i = i + 1;
    }
}

fn main() {}
