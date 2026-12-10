pub fn apply_ref<F: FnMut(&i32) -> i32>(mut f: F, mut x: i32) -> i32
//@ req true;
//@ ens true;
{
    x += 1;
    f(&x)
}
