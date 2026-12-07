struct Pair {
    a: u32,
    b: u32,
}

fn immut_scalar_local()
//@ req true;
//@ ens true;
{
    let x = 1u32;
    let p = &raw const x;
    //@ assert ref_origin(p) == p;
}

fn mut_scalar_local()
//@ req true;
//@ ens true;
{
    let mut x = 2u32;
    let p = &raw mut x;
    //@ assert ref_origin(p) == p;
}

fn struct_local()
//@ req true;
//@ ens true;
{
    let s = Pair { a: 1, b: 2 };
    let p = &raw const s;
    //@ assert ref_origin(p) == p;
}

fn array_local()
//@ req true;
//@ ens true;
{
    let a = [1u8];
    let p = &raw const a;
    //@ assert ref_origin(p) == p;
    //@ close [1/2]array_(p as *u8, 1, _);
}

fn by_value_param(x: u32)
//@ req true;
//@ ens true;
{
    let p = &raw const x;
    //@ assert ref_origin(p) == p;
}

fn raw_ptr_param_not_origin(p: *const u32)
//@ req true;
//@ ens true;
{
    //@ assert ref_origin(p) == p; //~should_fail
}
