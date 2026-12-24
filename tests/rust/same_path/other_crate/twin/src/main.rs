// verifast_options{extern_spec:dep=../dep/spec/lib.rsspec}

// The crate dep has two types with the path dep::f::P, with 1 byte and with 8. Its spec file describes the first. They were
// taken for one type.
unsafe fn eq() -> bool //~should_fail
//@ req true;
//@ ens result == true;
{
    let m = std::mem::size_of::<<dep::First as dep::Get>::T>();
    let n = std::mem::size_of::<<dep::Second as dep::Get>::T>();
    m == n
}

fn main() {
    unsafe { if !eq() { *(8 as *mut u8) = 1; } }
}
