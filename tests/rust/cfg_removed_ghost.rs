// Ghost annotations in code that `#[cfg]` removes (here: `kani`, which is not set) belong to no compiled item: they are
// ignored entirely, and each kept item keeps exactly its own annotations. Before, they went to an enclosing kept item (a
// parse error, or ghost declarations of a removed module that were declared anyway).
// See cfg_removed_next_fn_refused.rs, cfg_removed_two_defs*.rs and cfg_removed_mod_pred_refused.rs.

#[path = "cfg_removed/inner_cfg.rs"]
mod inner_cfg; // removed by its `#![cfg(kani)]`

#[cfg(kani)]
fn removed(x: i32) -> i32
//@ req true;
//@ ens result == 7;
{
    x
}

fn kept_after_removed(x: i32) -> i32
//@ req true;
//@ ens result == x;
{
    x
}

struct S;

#[cfg(kani)]
impl S {
    fn a() -> i32
    //@ req true;
    //@ ens result == 5;
    {
        5
    }
}

#[cfg_attr(not(kani), cfg(any()))]
fn removed_by_cfg_attr() -> i32
//@ req true;
//@ ens result == 6;
{
    6
}

#[cfg_attr(not(kani), cfg_attr(not(kani), cfg(false)))]
fn removed_by_nested_cfg_attr() -> i32
//@ req true;
//@ ens false;
{
    6
}

#[cfg_attr(kani, cfg(false))]
fn kept_by_cfg_attr() -> i32
//@ req true;
//@ ens result == 8;
{
    8
}

trait T {
    #[cfg(kani)]
    unsafe fn g() -> u8;
    //@ req true;
    //@ ens false;
    unsafe fn h() -> u8;
    //@ req true;
    //@ ens result == 1;
}

impl T for S {
    unsafe fn h() -> u8
    //@ req true;
    //@ ens result == 1;
    {
        1
    }
}

#[cfg(kani)]
mod verify {
    /*@
    pred hidden() = true;
    @*/

    #[kani::proof]
    fn check() {
        let x: u8 = kani::any();
        //@ assert false;
    }
}

#[cfg(kani)]
#[kani::proof]
fn check2() {
    //@ assert false;
}

mod inner {
    #![cfg(kani)]
    /*@
    pred hidden_inner() = true;
    @*/
}

/*@
pred kept_pred() = true;
@*/

enum E {
    A,
    #[cfg(kani)]
    B,
}

unsafe fn arms(e: E) -> i32
//@ req true;
//@ ens result == 1;
{
    match e {
        E::A => 1,
        #[cfg(kani)]
        E::B => {
            //@ assert false;
            2
        }
    }
}

fn main() {
    let x = kept_after_removed(3);
    //@ assert x == 3;
    let y = kept_by_cfg_attr();
    //@ assert y == 8;
    let z = unsafe { <S as T>::h() };
    //@ assert z == 1;
    let w = unsafe { arms(E::A) };
    //@ assert w == 1;
    #[cfg(kani)]
    {
        //@ assert false;
    }
    #[cfg(kani)]
    let v = { /*@ assert false; @*/ 0 };
    //@ close kept_pred();
    //@ open kept_pred();
}
