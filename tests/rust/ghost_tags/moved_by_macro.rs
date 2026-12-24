// A macro, called through a `!` that comes from a variable, moves the tag after the code that follows the ghost
// command in the text, so the ghost command would run at another place. Must fail (run with `!`).
unsafe fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    let mut x = 0;
    macro_rules! swap {
        ($a:tt $b:tt $c:tt $d:tt $e:tt $($r:tt)*) => { $($r)* $a $b $c $d $e };
        ($($r:tt)*) => { $($r)* };
    }
    macro_rules! call { ($bang:tt) => {
        swap $bang { //@ assert true;
            x = 1;
        }
    } }
    call!(!);
    x
}

fn main() {}
