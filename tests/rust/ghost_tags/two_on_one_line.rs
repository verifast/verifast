// Two ghost commands on one line. Each tag runs its own ghost command (before, both tags ran the first one, so this
// failed at the second `open`).
/*@
pred P() = true;
pred Q() = true;
@*/
unsafe fn f() -> i32
//@ req P();
//@ ens Q();
{
    /*@ open P(); @*/ let x = 1; /*@ close Q(); @*/
    x
}

fn main() {}
