// As unsafe_cell.rs; the module is named std and comes out of a macro. It has a trait and a fn.

#![no_std]
#![allow(dead_code)]

macro_rules! make {
    ($m:ident) => {
        mod $m { //~should_fail
            pub mod process { pub fn abort() {} }
            pub mod marker { pub trait Freeze {} }
        }
    };
}

make!(std);

fn main() {}
