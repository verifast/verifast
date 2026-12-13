// Argument-position `impl Trait` parameters. rustc names the corresponding type
// parameters after their bounds (e.g. `impl Copy`), which is not a valid identifier.

unsafe fn ignore(_x: impl Copy)
//@ req true;
//@ ens true;
{
}

unsafe fn ignore_both(_x: impl Copy, _y: impl Copy + Send)
//@ req true;
//@ ens true;
{
}

unsafe fn caller()
//@ req true;
//@ ens true;
{
    ignore(42u8);
    ignore_both(1u16, 2u32);
}
