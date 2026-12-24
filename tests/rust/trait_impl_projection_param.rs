// A call of a trait fn on a struct whose trait impl has a type parameter that occurs only in a where-clause
// (`impl<T, I: Source<Item = T>> Iterator for Limited<I>`), as in core's GenericSplitN. VeriFast used to crash here
// (Not_found, looking T up in the match of the impl's header). Now T is bound from the impl's projection clause
// (T := <Counter as Iterator>::Item) and the call is routed to the impl fn. This VeriFast does not normalize that
// projection to u8, so it refuses the call with a type error ("Type mismatch. Actual: <Counter as
// std::iter::Iterator<>>::Item. Expected: u8."): a refusal, not a crash. (testsuite.mysh: `!verifast`.)

trait Source: Iterator {}

struct Counter {
    n: u8,
}

impl Iterator for Counter {
    type Item = u8;

    fn next(&mut self) -> Option<u8>
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <Counter>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Counter>.own(t, s1) &*& <std::option::Option<u8>>.own(t, result);
    {
        //@ close std::option::Option_own::<u8>(t, std::option::Option::None);
        None
    }
}

impl Source for Counter {}

struct Limited<I> {
    iter: I,
    count: usize,
}

impl<T, I: Source<Item = T>> Iterator for Limited<I> {
    type Item = T;

    fn next(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <Limited<I>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Limited<I>>.own(t, s1) &*& <std::option::Option<T>>.own(t, result);
    {
        //@ close std::option::Option_own::<T>(t, std::option::Option::None);
        None
    }
}

unsafe fn take_one(l: &mut Limited<Counter>)
//@ req thread_token(?t) &*& *l |-> ?l0 &*& <Limited<Counter>>.own(t, l0);
//@ ens thread_token(t) &*& *l |-> ?l1 &*& <Limited<Counter>>.own(t, l1);
{
    let r = l.next();
    //@ leak <std::option::Option<u8>>.own(t, r);
    std::mem::forget(r);
}

fn main() {}
