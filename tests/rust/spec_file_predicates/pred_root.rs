// A predicate that a spec file only declares must not get a body in the program.
// With this body, two whole lifetime tokens can be merged, which gives 2 <= 1, so anything can be verified.
/*@
pred lifetime_token(k: lifetime_t;) = true; //~should_fail
@*/
fn main() {
    unsafe {
        //@ let k = begin_lifetime();
        //@ close lifetime_token(k);
        //@ merge_fractions lifetime_token(k);
        //@ lifetime_token_inv(k);
        *(8 as *mut u32) = 42;
    }
}
