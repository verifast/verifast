pub fn swap_elem(a: &mut [u32; 4], i: usize, j: usize) {
    //@ assert true;
    let x = a[i];
    let y = a[j];
    a[i] = y;
    a[j] = x;
}

pub fn promoted_const_slice() -> &'static [u32] {
    //@ assert true;
    &[1, 2, 3]
}
