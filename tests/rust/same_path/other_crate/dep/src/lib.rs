pub fn one() -> u8 { 2 }

pub trait Get { type T; }
pub struct First;
pub struct Second;

// Two types with the path dep::f::P
pub mod f {
    pub struct P { pub x: u8 }
    impl crate::Get for crate::First { type T = P; }
}
pub fn f() {
    pub struct P { pub x: u64 }
    impl crate::Get for crate::Second { type T = P; }
}
