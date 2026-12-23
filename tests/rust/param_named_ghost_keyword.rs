// A parameter whose name is a keyword only in ghost code, such as `pred` in core::slice::Split::new(slice, pred). In ghost
// code, `pred` between backquotes is the identifier pred (the escape the lexer has for any word in a ghost range).

unsafe fn add_one(pred: u8) -> u8
//@ req thread_token(?t) &*& `pred` < 10;
//@ ens thread_token(t) &*& result == `pred` + 1;
{
    pred + 1
}

// Must fail: the result is `pred` + 1.
unsafe fn add_one_wrong(pred: u8) -> u8
//@ req thread_token(?t) &*& `pred` < 10;
//@ ens thread_token(t) &*& result == `pred` + 1;
{
    let r = pred + 1;
    //@ assert r == `pred` + 2; //~should_fail
    r
}

// As in Split::new: the contract speaks of the own of the parameter.
unsafe fn keep<P>(pred: P) -> P
//@ req thread_token(?t) &*& <P>.own(t, `pred`);
//@ ens thread_token(t) &*& <P>.own(t, result) &*& result == `pred`;
{
    pred
}

// Must fail: the result is the parameter `pred`.
unsafe fn keep_wrong<P>(pred: P) -> P
//@ req thread_token(?t) &*& <P>.own(t, `pred`);
//@ ens thread_token(t) &*& <P>.own(t, result);
{
    let r = pred;
    //@ assert r != `pred`; //~should_fail
    r
}

fn main() {}
