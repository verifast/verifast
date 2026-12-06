// `offset_from` returns the distance in units of T, not in bytes.

// SOUNDNESS. The distance between neighboring u32s is 1. VeriFast used to believe that it is 4, and treated the null write as dead code.
unsafe fn neighbors(p: *const u32) -> isize
//@ req pointer_within_limits(p + 1) == true;
//@ ens result == 4; //~should_fail
{
    let q = p.add(1);
    //@ div_rem_nonneg_unique(q as usize - p as usize, std::mem::size_of::<u32>(), 1, 0);
    q.offset_from(p)
}

unsafe fn reachable_null_write(p: *const u32)
//@ req pointer_within_limits(p + 1) == true;
//@ ens true;
{
    let q = p.add(1);
    //@ div_rem_nonneg_unique(q as usize - p as usize, std::mem::size_of::<u32>(), 1, 0);
    let null = std::ptr::null_mut::<u8>();
    if q.offset_from(p) == 1 {
        *null = 1; //~should_fail
    }
}

// Positive: the distance between p and p + n is n, as in the spec of NonNull::offset_from_unsigned proposed for slice::iter.
unsafe fn distance<T>(p: *const T, n: usize) -> isize
/*@
req 0 < std::mem::size_of::<T>() &*& n * std::mem::size_of::<T>() <= isize::MAX &*& n <= isize::MAX &*&
    0 <= n * std::mem::size_of::<T>() &*& pointer_within_limits(p + n) == true;
@*/
//@ ens result == n;
{
    let q = p.add(n);
    //@ div_rem_nonneg_unique(q as usize - p as usize, std::mem::size_of::<T>(), n, 0);
    q.offset_from(p)
}

// Positive: the distance can be negative.
unsafe fn negative(p: *mut u16) -> isize
//@ req pointer_within_limits(p + 1) == true;
//@ ens result == -1;
{
    let q = p.add(1);
    /*@
    {
        let d = p as usize - q as usize;
        let size = std::mem::size_of::<u16>();
        assert d == -2 &*& size == 2;
        div_rem(d, size);
        if d / size < -1 {} else if d / size > -1 {} else {}
        assert d / size == -1 &*& d % size == 0;
    }
    @*/
    p.offset_from(q)
}

// A zero-sized T: offset_from panics.
unsafe fn zero_sized(p: *const ()) -> isize
//@ req true;
//@ ens true;
{
    p.offset_from(p) //~should_fail
}

unsafe fn maybe_zero_sized<T>(p: *const T) -> isize
//@ req true;
//@ ens true;
{
    p.offset_from(p) //~should_fail
}

// Different allocations.
unsafe fn different_allocations(p: *const u8, q: *const u8) -> isize
//@ req isize::MIN <= q as usize - p as usize &*& q as usize - p as usize <= isize::MAX;
//@ ens true;
{
    //@ div_rem(q as usize - p as usize, 1);
    q.offset_from(p) //~should_fail
}

// Not a multiple of the size.
unsafe fn not_a_multiple(p: *const u32, q: *const u32) -> isize
/*@
req (q as pointer).provenance == (p as pointer).provenance &*& q as usize == p as usize + 2;
@*/
//@ ens true;
{
    q.offset_from(p) //~should_fail
}

fn main() {}
