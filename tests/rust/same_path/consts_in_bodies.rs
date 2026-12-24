// Two consts or statics inside bodies may have the same path. Macros such as const_assert! and those for logging make them.
// VeriFast does not go by their paths.
#![allow(dead_code)]

macro_rules! const_assert {
    ($x:expr) => {
        const _: [(); 0 - !{ const ASSERT: bool = $x; ASSERT } as usize] = [];
    };
}
const_assert!(std::mem::size_of::<u16>() == 2);
const_assert!(std::mem::align_of::<u8>() == 1);

macro_rules! event {
    ($n:expr) => {{
        static CALLSITE: u8 = $n;
        let _ = &CALLSITE;
    }};
}
fn logs() {
    event!(1);
    event!(2);
}

unsafe fn values() -> u8
//@ req true;
//@ ens result == 3;
{
    let a = { const K: u8 = 1; K };
    let b = { const K: u8 = 2; K };
    a + b
}

unsafe fn wrong_value() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{
    let _a = { const K: u8 = 1; K };
    let b = { const K: u8 = 2; K };
    b
}

fn main() {}
