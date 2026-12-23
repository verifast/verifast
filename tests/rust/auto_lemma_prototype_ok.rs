// An autolemma can be declared before its body. It is used automatically after its proof.
/*@
fix count(xs: list<i32>) -> i32 {
    match xs {
        nil => 0,
        cons(h, t) => 1 + count(t)
    }
}

lem_auto(count(xs)) count_nonneg(xs: list<i32>);
    req true;
    ens 0 <= count(xs);

lem_auto(count(xs)) count_nonneg(xs: list<i32>)
    req true;
    ens 0 <= count(xs);
{
    match xs {
        nil => {}
        cons(h, t) => { count_nonneg(t); }
    }
}

lem user(xs: list<i32>)
    req true;
    ens count(xs) + 1 > 0;
{
}
@*/

fn main() {}
