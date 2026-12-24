// Two autolemmas that are declared before their bodies. Without the fix, each was used in the proof of the other, so both verified.
/*@
pred flag(x: i32;) = true;
pred glag(x: i32;) = true;

lem_auto l();
    req flag(?x);
    ens flag(x) &*& false;
lem_auto m();
    req glag(?x);
    ens glag(x) &*& false;

lem mkf()
    req true;
    ens flag(5);
{
    close flag(5);
}

lem mkg()
    req true;
    ens glag(5);
{
    close glag(5);
}

lem_auto l()
    req flag(?x);
    ens flag(x) &*& false; //~should_fail
{
    mkg();
}
@*/

/*@
lem_auto m()
    req glag(?x);
    ens glag(x) &*& false;
{
    mkf();
}
@*/

fn main() {}
