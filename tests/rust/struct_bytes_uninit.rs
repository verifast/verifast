// open_struct turns the fields of a struct into bytes, also if some fields are uninitialized. Those bytes must not count
// as the bytes of a value of the struct type: from_u8s_ would then give an initialized struct, and the program could read
// memory that was never written.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

pub struct S { a: u8, b: u8 }

unsafe fn get_a(p: *mut S) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> v;
//@ on_unwind_ens false;
{
    //@ open_points_to(p);
    let x = (*p).a;
    //@ close_points_to(p);
    x
}

fn read_uninit() -> u8 {
    unsafe {
        let layout = Layout::new::<S>();
        let p = alloc(layout) as *mut S;
        if p.is_null() {
            handle_alloc_error(layout);
        }
        //@ std::alloc::alloc_aligned(p as *u8);
        //@ close_struct(p);
        //@ open_struct(p);
        //@ from_u8s_::<S>(p);
        let x = get_a(p); //~should_fail
        //@ leak *p |-> _ &*& std::alloc::alloc_block(_, _);
        x
    }
}

// The bytes can be used again, as a struct or to free the memory.
fn ok() {
    unsafe {
        let layout = Layout::new::<S>();
        let p = alloc(layout) as *mut S;
        if p.is_null() {
            handle_alloc_error(layout);
        }
        //@ std::alloc::alloc_aligned(p as *u8);
        //@ close_struct(p);
        (*p).a = 1;
        (*p).b = 2;
        let x = (*p).a;
        //@ assert x == 1;
        //@ open_struct(p);
        dealloc(p as *mut u8, layout);
    }
}

// An initialized value stays the same.
unsafe fn ok_value(p: *mut S)
//@ req *p |-> ?v &*& p as usize != 0 &*& std::mem::size_of::<S>() != 0;
//@ ens *p |-> v;
{
    //@ to_u8s_::<S>(p);
    //@ from_u8s_::<S>(p);
}

fn main() {}
