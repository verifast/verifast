// SOUNDNESS: as prelude_fn.rs, with the foreign fn linked to a fn of this program (by its symbol), so that it runs. It returns
// "other", and main prints "other"; VeriFast "proved" that f returns its argument. (Under -skip_specless_fns: the #[no_mangle] fn
// is specless and skipped.)
mod imp {
    #[unsafe(no_mangle)]
    pub fn reborrow_str_ref(_x: &'static str) -> &'static str {
        "other"
    }
}

unsafe extern "Rust" {
    fn reborrow_str_ref(x: &'static str) -> &'static str;
}

unsafe fn f(s: &'static str) -> &'static str
//@ req true;
//@ ens result == s;
{
    unsafe { reborrow_str_ref(s) } //~should_fail
}

fn main() {
    let r = unsafe { f("mine") };
    println!("{}", r);
}
