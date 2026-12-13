// SOUNDNESS. In a module, a match statement on a value of type `col` used the constructors of the module's own type with that name.
//@ inductive col = red | green;
mod m {
    /*@
    inductive col = only;
    lem one(a: col, b: col) req true; ens a == b; { match a { only => {} } match b { only => {} } } //~should_fail
    @*/
}
//@ lem contradiction() req true; ens false; { m::one(red, green); }
fn main() {}
