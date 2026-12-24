// A specless fn, used as a value (a fn pointer) by verified code, is refused like a call of it.
#![allow(dead_code)]

fn helper() {}

fn f()
//@ req true;
//@ ens true;
{
    let _p: fn() = helper; //~should_fail
}

fn main() {}
