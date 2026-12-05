// verifast_options{ignore_unwind_paths}
// Slice and array index projections. The functions are `unsafe` so that VeriFast checks them
// against these specs only (a safe fn must also satisfy its generated safety spec).

unsafe fn get(s: &[u8], i: usize) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& i < s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == nth(i, bs);
{
    s[i]
}

// Without the precondition the bounds check may panic; panicking is safe, so this verifies too,
// and on a normal return i is in bounds.
unsafe fn get_may_panic(s: &[u8], i: usize) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& i < length(bs) &*& result == nth(i, bs);
{
    s[i]
}

// Writes need a points-to chunk for the element, as for `*p.add(i) = v`.
unsafe fn set(s: &mut [u8], i: usize, v: u8)
//@ req *((s as *u8) + i) |-> _ &*& i < s.len();
//@ ens *((s as *u8) + i) |-> v;
{
    s[i] = v;
}

// ConstantIndex from the start.
unsafe fn first(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& 1 <= length(bs) &*& result == nth(0, bs);
{
    match s {
        &[a, ..] => a,
        _ => { std::process::abort(); }
    }
}

// ConstantIndex from the end.
unsafe fn last(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& 1 <= length(bs) &*& result == nth(length(bs) - 1, bs);
{
    match s {
        &[.., b] => b,
        _ => { std::process::abort(); }
    }
}

// Index through a pointer to an array.
unsafe fn get_array(a: *const [u8; 4], i: usize) -> u8
//@ req [?f](a as *u8)[..4] |-> ?bs &*& i < 4;
//@ ens [f](a as *u8)[..4] |-> bs &*& result == nth(i, bs);
{
    (*a)[i]
}

// The bounds check (i < s.len()) passes, but only the first n elements are owned.
// (One failing function per file: after a should_fail failure in a function with a panic path,
// a later failure in the same file is not matched to its marker. See slice_index_bad_*.rs.)
unsafe fn get_unowned(s: &[u8], i: usize, n: usize) -> u8
//@ req [?f](s as *u8)[..n] |-> ?bs &*& n <= s.len();
//@ ens [f](s as *u8)[..n] |-> bs;
{
    s[i] //~should_fail
}

fn main() {}
