// The same from inside a module: the name of a predicate instance is looked up as an absolute name first.
mod m {
    //@ pred lifetime_token(k: lifetime_t;) = true; //~should_fail
}
fn main() {}
