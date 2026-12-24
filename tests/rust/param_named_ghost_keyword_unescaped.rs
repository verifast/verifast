// Must be refused: without the backquotes, `pred` in ghost code is the keyword, so this contract is a parse error.
unsafe fn add_one(pred: u8) -> u8
//@ req pred < 10;
//@ ens result == pred + 1;
{
    pred + 1
}

fn main() {}
