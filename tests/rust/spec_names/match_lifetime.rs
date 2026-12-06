// SOUNDNESS. The same with a type of the prelude: it gave that all lifetimes are equal.
mod m {
    /*@
    inductive lifetime_t = only;
    lem one(a: lifetime_t, b: lifetime_t) req true; ens a == b; { match a { only => {} } match b { only => {} } } //~should_fail
    @*/
}
fn main() {
    unsafe {
        //@ let k = begin_lifetime();
        //@ let k1 = begin_lifetime();
        //@ m::one(k, k1);
        //@ merge_fractions lifetime_token(k);
        //@ lifetime_token_inv(k);
        *(8 as *mut u32) = 42;
    }
}
