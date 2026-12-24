// Trait impl fns whose specs imply the trait fn's spec, for self types other
// than a non-generic struct. VeriFast checks each impl fn's spec against the
// trait fn's spec, so calls through the trait may rely on the trait fn's spec.

unsafe fn assert(_b: bool)
//@ req _b;
//@ ens true;
{
    if !_b { //~allow_dead_code
        assert(_b); //~allow_dead_code
    }
}

trait Tr {
    unsafe fn m(x: i32) -> i32;
    //@ req 0 <= x &*& x <= 1000;
    //@ ens x <= result &*& result <= x + 10;
}

enum E { A, B }

impl Tr for E {
    unsafe fn m(y: i32) -> i32
    //@ req 0 <= y &*& y <= 2000;
    //@ ens result == y + 1;
    {
        y + 1
    }
}

struct W<T>(T);

impl<T> Tr for W<T> {
    unsafe fn m(x: i32) -> i32
    //@ req 0 <= x;
    //@ ens result == x;
    {
        x
    }
}

impl Tr for i32 {
    unsafe fn m(x: i32) -> i32
    //@ req x <= 1000;
    //@ ens result == x + 10;
    {
        x + 10
    }
}

trait Tr2 {
    unsafe fn n() -> i32;
    //@ req true;
    //@ ens 0 <= result;
}

impl<X> Tr2 for X {
    unsafe fn n() -> i32
    //@ req true;
    //@ ens result == 5;
    {
        5
    }
}

mod m {
    pub trait Tr3 {
        unsafe fn k() -> i32;
        //@ req true;
        //@ ens result != 0;
    }

    pub enum F { C }

    impl Tr3 for F {
        unsafe fn k() -> i32
        //@ req true;
        //@ ens result == 3;
        {
            3
        }
    }
}

// Impls written in a module that holds neither the self type nor the trait.

mod n {
    pub enum G { D }
}

mod p {
    impl crate::Tr for crate::n::G {
        unsafe fn m(x: i32) -> i32
        //@ req 0 <= x &*& x <= 1000;
        //@ ens result == x + 2;
        {
            x + 2
        }
    }

    pub mod q {
        impl crate::m::Tr3 for u16 {
            unsafe fn k() -> i32
            //@ req true;
            //@ ens result == 4;
            {
                4
            }
        }
    }
}

unsafe fn via_trait<T: Tr>(x: i32) -> i32
//@ req 0 <= x &*& x <= 1000;
//@ ens x <= result &*& result <= x + 10;
{
    T::m(x)
}

unsafe fn via_trait2<T: Tr2>() -> i32
//@ req true;
//@ ens 0 <= result;
{
    T::n()
}

fn main() {
    unsafe {
        let a = <E as Tr>::m(5);
        assert(5 <= a);
        assert(a <= 15);
        let b = <W<u8> as Tr>::m(5);
        assert(5 <= b);
        assert(b <= 15);
        let c = <i32 as Tr>::m(5);
        assert(5 <= c);
        assert(c <= 15);
        let d = via_trait::<E>(7);
        assert(7 <= d);
        assert(d <= 17);
        let e = via_trait::<W<bool>>(7);
        assert(7 <= e);
        assert(e <= 17);
        let f = via_trait::<i32>(7);
        assert(7 <= f);
        assert(f <= 17);
        let g = <u8 as Tr2>::n();
        assert(0 <= g);
        let h = via_trait2::<E>();
        assert(0 <= h);
        let k = <m::F as m::Tr3>::k();
        assert(k != 0);
        let l = <n::G as Tr>::m(5);
        assert(5 <= l);
        assert(l <= 15);
        let o = via_trait::<n::G>(7);
        assert(7 <= o);
        assert(o <= 17);
        let r = <u16 as m::Tr3>::k();
        assert(r != 0);
    }
}
