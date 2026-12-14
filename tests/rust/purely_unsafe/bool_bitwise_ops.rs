// `&`, `|` and `^` on `bool` operands evaluate both operands and compute the logical and, or and exclusive or.

unsafe fn bool_and(a: bool, b: bool) -> bool
//@ req true;
//@ ens result == (a && b);
{
    a & b
}

unsafe fn bool_or(a: bool, b: bool) -> bool
//@ req true;
//@ ens result == (a || b);
{
    a | b
}

unsafe fn bool_xor(a: bool, b: bool) -> bool
//@ req true;
//@ ens result == (a != b);
{
    a ^ b
}

unsafe fn in_bounds(exhausted: bool, start: usize, end: usize, len: usize) -> bool
//@ req true;
//@ ens result == (!exhausted && start <= end && end < len);
{
    !exhausted & (start <= end) & (end < len)
}

unsafe fn compound(a: bool, b: bool) -> bool
//@ req true;
//@ ens result == (a && !b);
{
    let mut x = a;
    x ^= b;
    x &= !b | !a;
    x |= a & b;
    x ^ b
}

fn main() {
    unsafe {
        let t = bool_and(true, false);
        //@ assert t == false;
        let u = bool_or(false, true);
        //@ assert u == true;
        let v = bool_xor(true, true);
        //@ assert v == false;
        let w = in_bounds(false, 1, 2, 3);
        //@ assert w == true;
        let c = compound(true, false);
        //@ assert c == true;
        let d = compound(true, true);
        //@ assert d == false;
    }
}
