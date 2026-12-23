// A function whose precondition contains a nested `ens` clause is verified against that nested clause;
// its top-level `ens` clause is not checked. So produce_fn_ptr_chunk must not assume the top-level clause
// after `call()`.

/*@

fn_type FalsePost() = unsafe fn(x: i32) -> i32;
    req true;
    ens false;

fn_type Inc2() = unsafe fn(x: i32) -> i32;
    req x < 100;
    ens result == x + 2;

@*/

unsafe fn f(x: i32) -> i32
//@ req true &*& ens true;
//@ ens false;
{ 0 }

unsafe fn inc(x: i32) -> i32
//@ req x < 100 &*& ens result == x + 1;
//@ ens result == x + 2;
{ x + 1 }

fn test_false_post() {
    unsafe {
        /*@
        produce_fn_ptr_chunk FalsePost(f)()(x) {
            let outcome = call();
        } //~should_fail
        @*/
        let fp: unsafe fn(i32) -> i32 = f;
        let r = fp(0);
        //@ assert false;
        std::process::abort();
    }
}

fn test_wrong_result() {
    unsafe {
        /*@
        produce_fn_ptr_chunk Inc2(inc)()(x) {
            let outcome = call();
        } //~should_fail
        @*/
        let fp: unsafe fn(i32) -> i32 = inc;
        let r = fp(1);
        //@ assert r == 3;
        if r != 3 { std::hint::unreachable_unchecked(); }
    }
}

fn main() {
    test_false_post();
    test_wrong_result();
}
