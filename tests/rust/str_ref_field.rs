// A struct with a `&str` field: its points-to assertion is the plain points-to of a fat pointer,
// as for a `&[T]` field. The field's value (address and length) is kept exactly.

struct S<'a> {
    s: &'a str,
    n: u8,
}

struct M<'a> {
    s: &'a mut str,
}

unsafe fn get_s<'a>(x: *const S<'a>) -> &'a str
//@ req (*x).s |-> ?v &*& v.len() == 3;
//@ ens (*x).s |-> v &*& result == v &*& result.len() == 3;
{
    (*x).s
}

unsafe fn set_s<'a>(x: *mut S<'a>, v: &'a str)
//@ req (*x).s |-> _;
//@ ens (*x).s |-> v;
{
    (*x).s = v;
}

unsafe fn swap_s<'a>(x: *mut S<'a>, y: *mut S<'a>)
//@ req (*x).s |-> ?vx &*& (*y).s |-> ?vy;
//@ ens (*x).s |-> vy &*& (*y).s |-> vx;
{
    let t = (*x).s;
    (*x).s = (*y).s;
    (*y).s = t;
}

unsafe fn get_m<'a>(x: *mut M<'a>) -> *mut str
//@ req (*x).s |-> ?v;
//@ ens (*x).s |-> v &*& result == v as *mut str;
{
    (*x).s as *mut str
}

unsafe fn get_s_wrong_len<'a>(x: *const S<'a>) -> &'a str
//@ req (*x).s |-> ?v &*& v.len() == 3;
//@ ens (*x).s |-> v &*& result.len() == 4; //~should_fail
{
    (*x).s
}

fn main() {}
