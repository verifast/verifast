fn get(s: &[u8], i: usize, j: usize) -> u8
{
    let k = i;
    let r = s[k];
    r
}
fn first(s: &[u8]) -> u8 { match s { &[a, ..] => a, _ => 0 } }
fn last(s: &[u8]) -> u8 { match s { &[.., b] => b, _ => 0 } }
fn second_last(s: &[u8]) -> u8 { match s { &[.., b, _] => b, _ => 0 } }
