// verifast_options{ignore_unwind_paths}
// Off-by-one read (s[i + 1]) against a spec about element i.

unsafe fn get_off_by_one(s: &[u8], i: usize) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& i + 1 < s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == nth(i, bs); //~should_fail
{
    s[i + 1]
}

fn main() {}
