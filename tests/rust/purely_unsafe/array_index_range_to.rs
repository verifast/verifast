// A call of `<[u8; 4] as IndexMut<RangeTo<usize>>>::index_mut` uses the spec given in
// array_index_range_to.rsspec for the impl for `[T; N]`, with T = u8 and N = 4.

unsafe fn first_two(a: &mut [u8; 4]) -> &mut [u8]
//@ req (a as *u8)[..4] |-> ?elems;
//@ ens (a as *u8)[..4] |-> elems &*& result as *u8 == a as *u8 &*& result.len() == 2;
{
    &mut a[..2]
}

fn main() {}
