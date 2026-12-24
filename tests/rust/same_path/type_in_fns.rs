// Two fns in two blocks of a fn have the same path, f::g, and so do the structs inside them, f::g::S.
#![allow(dead_code)]
pub trait Get { type T; }
pub struct First;
pub struct Second;

fn f() {
    {
        fn g() {
            pub struct S { x: u8 }
            impl Get for First { type T = S; }
        }
    }
    {
        fn g() { //~should_fail
            pub struct S { x: u64 }
            impl Get for Second { type T = S; }
        }
    }
}

unsafe fn eq() -> bool
//@ req true;
//@ ens result == true;
{
    let m = std::mem::size_of::<<First as Get>::T>();
    let n = std::mem::size_of::<<Second as Get>::T>();
    m == n
}

fn main() {
    unsafe { if !eq() { *(8 as *mut u8) = 1; } }
}
