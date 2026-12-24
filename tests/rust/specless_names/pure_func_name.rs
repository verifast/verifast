// SOUNDNESS: as root_prelude_fn.rs, with the name of `ptr_len`, a pure function that the MIR translator uses in the code of fn
// bodies (rust_translator_pure_funcs). A call of the real fn must not be taken for that function.
fn ptr_len(_x: *const [u8]) -> usize {
    7
}

unsafe fn f(s: *const [u8]) -> usize
//@ req true;
//@ ens result == ptr_len(s);
{
    ptr_len(s) //~should_fail
}

fn main() {}
