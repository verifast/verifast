// A plain `unsafe fn()` can outlive a lifetime that the fn was instantiated with, while the fn's body assumes that it is alive. VeriFast refuses to make a
// fn pointer chunk for a fn with type or lifetime parameters, so this is not a problem now; this test guards that.
/*@
fn_type absurd(k: lifetime_t) = unsafe fn();
    req [_]lifetime_dead_token(k);
    ens false;
@*/

unsafe fn dead_absurd<'a>() where 'a: 'a
//@ req [_]lifetime_dead_token('a);
//@ ens false;
{
    //@ assume(false);
}

unsafe fn boom()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    let _f: unsafe fn() = dead_absurd;
    //@ produce_fn_ptr_chunk absurd(dead_absurd)(k)() { call(); } //~should_fail
}
fn main() {}
