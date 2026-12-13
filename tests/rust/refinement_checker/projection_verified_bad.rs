pub fn f<I: Iterator, J: Iterator<Item = I::Item>>(mut i: I, _j: J) -> Option<I::Item> {
    let x: Option<I::Item> = i.next();
    let r = Option::or::<>(x, None);
    r
}

pub fn size<I: Iterator, J: Iterator>() -> usize {
    let n = std::mem::size_of::<J::Item>();
    n
}

fn main() {}
