// item::<u8> and item::<u64> are different functions, but VeriFast's name for a function leaves out the generic
// arguments, so it cannot stand for the function pointer. Rust does not specify whether two instantiations of a generic
// function, or two uses of the same instantiation, give equal function pointers, so VeriFast must assume neither.
#![allow(unpredictable_function_pointer_comparisons)]

type F = unsafe fn() -> usize;

unsafe fn item<T>() -> usize
//@ req true;
//@ ens true;
{
    std::mem::size_of::<T>()
}

unsafe fn item_a() -> usize
//@ req true;
//@ ens true;
{
    1
}

unsafe fn item_b() -> usize
//@ req true;
//@ ens true;
{
    8
}

unsafe fn different_instantiations()
//@ req true;
//@ ens true;
{
    let p: F = item::<u8>;
    let q: F = item::<u64>;
    if p != q {
        //@ assert false; //~should_fail
    }
}

unsafe fn same_instantiation_twice()
//@ req true;
//@ ens true;
{
    let p: F = item::<u8>;
    let q: F = item::<u8>;
    if p != q {
        //@ assert false; //~should_fail
    }
}

unsafe fn same_instantiation_twice_maybe_equal()
//@ req true;
//@ ens true;
{
    let p: F = item::<u8>;
    let q: F = item::<u8>;
    if p == q {
        //@ assert false; //~should_fail
    }
}

struct S<T>(std::marker::PhantomData<T>);

impl<T> S<T> {
    unsafe fn size() -> usize
    //@ req true;
    //@ ens true;
    {
        std::mem::size_of::<T>()
    }
}

unsafe fn different_impl_instantiations()
//@ req true;
//@ ens true;
{
    let p: F = S::<u8>::size;
    let q: F = S::<u64>::size;
    if p != q {
        //@ assert false; //~should_fail
    }
}

unsafe fn different_fns()
//@ req true;
//@ ens true;
{
    let p: F = item_a;
    let q: F = item_b;
    if p != q {
        //@ assert false; //~should_fail
    }
}

unsafe fn reify_generic_fn() -> bool
//@ req true;
//@ ens true;
{
    let p: F = item::<u8>;
    let q: F = item::<u8>;
    p == q
}

fn main() {
    unsafe {
        different_instantiations();
        same_instantiation_twice();
        same_instantiation_twice_maybe_equal();
        different_impl_instantiations();
        different_fns();
        reify_generic_fn();
    }
}
