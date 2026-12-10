pub fn id_ref<'a, T: 'a>(x: &'a T) -> &'a T
//@ req true;
//@ ens result == x;
{
    x
}
