macro_rules! make_value {
    ($name:ident, $value:expr) => {
        fn $name() -> u8
        //@ req true;
        //@ ens result == 0;
        { $value }
    }
}
make_value!(first, 0);
make_value!(second, 1);
fn main() {}
