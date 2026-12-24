// Not two items with the same path: the same name in different modules or impls, a type and a fn with one name, constructors,
// several paths to one item, and `const _`.
#![allow(dead_code, non_camel_case_types)]
pub mod a {
    pub struct S { pub x: u8 }
    pub use self::S as R;
    pub enum E { A(u8), B { x: u8 }, C }
}
pub mod b {
    pub struct S { pub x: u64 }
    pub use crate::a::*;
}

pub struct both { x: u8 }
pub unsafe fn both()
//@ req true;
//@ ens true;
{}

pub struct Pair(pub u8, pub u8);
pub struct Unit;
const _: () = ();
const _: () = ();

unsafe fn uses()
//@ req true;
//@ ens true;
{
    let _r = a::R { x: 1 };
    let _s = b::S { x: 1000 };
    let _pair = Pair(1, 2);
    let _unit = Unit;
    let e = b::E::A(1);
    match e { a::E::A(_) => {} a::E::B { .. } => {} a::E::C => {} }
    both();
}

fn main() {}
