// A struct local whose address is not taken and that contains no arrays or unions is a value,
// so ghost code can refer to its fields.

pub struct Pair {
    a: u8,
    b: u8,
}

unsafe fn make_pair(a: u8, b: u8) -> Pair
//@ req true;
//@ ens result.a == a &*& result.b == b;
{
    let p = Pair { a, b };
    //@ assert p.a == a &*& p.b == b;
    p
}

fn main() {}
