// produce_fn_ptr_chunk for functions whose precondition contains a nested `ens` clause:
// after `call()`, the nested clause (the one the function is verified against) is available.

/*@

fn_type Inc1() = unsafe fn(x: i32) -> i32;
    req x < 100;
    ens result == x + 1;

@*/

unsafe fn inc(x: i32) -> i32
//@ req x < 100 &*& ens result == x + 1;
//@ ens true;
{ x + 1 }

unsafe fn inc_cond(x: i32) -> i32
//@ req x < 100 &*& if x < 0 { ens result == x + 1 } else { ens result == x + 1 &*& 0 < result };
//@ ens true;
{ x + 1 }

fn main() {
    unsafe {
        /*@
        produce_fn_ptr_chunk Inc1(inc)()(x) {
            let outcome = call();
        }
        @*/
        let fp: unsafe fn(i32) -> i32 = inc;
        let r = fp(1);
        //@ assert r == 2;
        if r != 2 { std::hint::unreachable_unchecked(); }

        /*@
        produce_fn_ptr_chunk Inc1(inc_cond)()(x) {
            let outcome = call();
        }
        @*/
        let fq: unsafe fn(i32) -> i32 = inc_cond;
        let s = fq(5);
        //@ assert s == 6;
        if s != 6 { std::hint::unreachable_unchecked(); }
    }
}
