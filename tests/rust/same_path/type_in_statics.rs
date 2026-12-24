// Two statics inside a fn may have the same path, but the types inside them may not.
#![allow(dead_code)]
fn f() {
    {
        static S: usize = { struct T { _a: u8 } std::mem::size_of::<T>() };
        let _ = &S;
    }
    {
        static S: usize = { struct T { _a: u16 } std::mem::size_of::<T>() }; //~should_fail
        let _ = &S;
    }
}

fn main() {}
