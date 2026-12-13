// The length of a non-ghost slice or `str` pointer is a `usize`, like any other non-ghost `usize`
// value, so `s.len() - k` cannot overflow.

unsafe fn slice_len_minus(s: &[u8], k: usize) -> usize
//@ req k <= s.len();
//@ ens result == s.len() - k;
{
    s.len() - k
}

unsafe fn str_len_minus(s: &str, k: usize) -> usize
//@ req k <= s.len();
//@ ens result == s.len() - k;
{
    s.len() - k
}

unsafe fn raw_slice_len_minus(s: *const [u16], k: usize) -> usize
//@ req k <= s.len();
//@ ens result == s.len() - k;
{
    s.len() - k
}

/*@

// A ghost slice pointer can have any length metadata.
lem ghost_slice_len_unbounded(s: *[u8])
    req true;
    ens s.len() <= usize::MAX; //~should_fail
{
}

@*/
