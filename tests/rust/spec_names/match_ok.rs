// The right constructors are accepted.
//@ inductive col = red | green;
mod m {
    /*@
    inductive col = only;
    lem cases(a: col) req true; ens a == red || a == green; { match a { red => {} green => {} } }
    @*/
}
fn main() {}
