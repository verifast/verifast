// verifast_options{ignore_unwind_paths}
// `[.., b]` (ConstantIndex from the end) binds the last element, not the second-to-last.

unsafe fn last_wrong(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 2 <= length(bs);
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == nth(length(bs) - 2, bs); //~should_fail
{
    match s {
        &[.., b] => b,
        _ => { std::process::abort(); }
    }
}

fn main() {}
