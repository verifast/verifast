pub fn f<I: Iterator, J: Iterator<Item = I::Item>>(mut i: I, _j: J) -> Option<I::Item> {
    let x: Option<I::Item> = i.next();
    Option::or::<>(x, None)
}

pub fn size<I: Iterator, J: Iterator>() -> usize {
    std::mem::size_of::<I::Item>()
}

fn main() {}
