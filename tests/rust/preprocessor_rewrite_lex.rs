// verifast_options{ignore_unwind_paths}

// The preprocessor rewrites `alloc(Layout::new::<T>()) as *mut T` and `dealloc(P as *mut u8, Layout::new::<T>())`
// without lexing T and P. It must not do so when T or P holds text that rustc lexes differently, such as the `/*` below:
// for rustc it opens a comment, so the lemmas planted after it are comments, not ghost text, and the calls of them fail.

use std::alloc::{Layout, alloc, handle_alloc_error, dealloc};

// The dealloc shape: `/*` inside P.
#[cfg(any())]
unsafe fn g(p: *mut u8) {
    dealloc(/* as *mut u8, Layout::new::<u8>())
}
/*@
lem planted_d(x: u8)
    req true;
    ens x == 7;
{
    assume(false);
}
@*/
{ */ p as *mut u8, Layout::new::<u8>);
}

// The alloc shape: `/*` inside T.
macro_rules! ignore { ($($t:tt)*) => {} }
ignore!(alloc(Layout::new::<X/*>()) as *mut X/*
/*@
lem planted_a(x: u8)
    req true;
    ens x == 7;
{
    assume(false);
}
@*/
*/ ( */ ));

fn via_dealloc_shape(x: u8) -> u8
//@ req true;
//@ ens result == 7;
{
    //@ planted_d(x); //~should_fail
    x
}

fn via_alloc_shape(x: u8) -> u8
//@ req true;
//@ ens result == 7;
{
    //@ planted_a(x); //~should_fail
    x
}

// Plain T and P are still rewritten, and verify.

struct Cell {
    v: u8
}

/*@

pred Cell(cell: *Cell; v: u8) =
    alloc_block_Cell(cell) &*&
    (*cell).v |-> v;

@*/

unsafe fn cell_new(v: u8) -> *mut Cell
//@ req true;
//@ ens Cell(result, v);
{
    let cell = alloc(Layout::new::<Cell>()) as *mut Cell;
    if cell.is_null() {
        handle_alloc_error(Layout::new::<Cell>());
    }
    (*cell).v = v;
    return cell;
}

unsafe fn cell_dispose(cell: *mut Cell)
//@ req Cell(cell, _);
//@ ens true;
{
    dealloc(cell as *mut u8, Layout::new::<Cell>());
}

fn main() {
    unsafe {
        let cell = cell_new(5);
        cell_dispose(cell);
    }
    via_dealloc_shape(1);
    via_alloc_shape(1);
}
