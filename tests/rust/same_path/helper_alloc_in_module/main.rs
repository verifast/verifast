// The preprocessor rewrites `alloc(Layout::new::<T>()) as *mut T` and `dealloc(p as *mut u8, Layout::new::<T>())` into calls of
// its helpers VeriFast_alloc and VF_free, which it appends to each file. In the file of the module m they are m::VeriFast_alloc
// and m::VF_free, and are translated as the crate root's are.
mod m;

fn main() {
    unsafe { m::roundtrip(); }
}
