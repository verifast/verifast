// Integer `as` casts wrap (Rust reference, "Numeric cast").

// core's u8::is_utf8_char_boundary body.
fn is_utf8_char_boundary(b: u8) -> bool
//@ req true;
//@ ens result == (b < 128 || b >= 192);
{
    (b as i8) >= -0x40
}

fn u8_to_i8(x: u8) -> i8
//@ req true;
//@ ens result == if x < 128 { x } else { x - 256 };
{
    x as i8
}

fn i8_to_u8(x: i8) -> u8
//@ req true;
//@ ens result == if x < 0 { x + 256 } else { x };
{
    x as u8
}

// Sign extension then reinterpretation: -1i8 as u16 == 65535.
fn i8_to_u16(x: i8) -> u16
//@ req true;
//@ ens result == if x < 0 { x + 65536 } else { x };
{
    x as u16
}

fn i32_to_u32(x: i32) -> u32
//@ req true;
//@ ens result == if x < 0 { x + 4294967296 } else { x };
{
    x as u32
}

// Narrowing of an in-range value is the identity.
unsafe fn u32_to_u8_small(x: u32) -> u8
//@ req x < 256;
//@ ens result == x;
{
    x as u8
}

// Narrowing within one wrap: 256 <= x < 512 gives x - 256.
unsafe fn u32_to_u8_one_wrap(x: u32) -> u8
//@ req 256 <= x && x < 512;
//@ ens result == x - 256;
{
    x as u8
}

// Widening casts are value-preserving.
fn u8_to_u32(x: u8) -> u32
//@ req true;
//@ ens result == x;
{
    x as u32
}

fn bool_to_u8(b: bool) -> u8
//@ req true;
//@ ens result == if b { 1 } else { 0 };
{
    b as u8
}

// `>= -0x41` also accepts 0xBF, a continuation byte.
fn boundary_off_by_one(b: u8) -> bool
//@ req true;
//@ ens result == (b < 128 || b >= 192); //~should_fail
{
    (b as i8) >= -0x41
}

// `x as i8 == x` does not hold for x >= 128.
fn u8_to_i8_identity(x: u8) -> i8
//@ req true;
//@ ens result == x; //~should_fail
{
    x as i8
}

// `x as u8 == x` does not hold for x < 0.
fn i8_to_u8_identity(x: i8) -> u8
//@ req true;
//@ ens result == x; //~should_fail
{
    x as u8
}

// Known incompleteness, not a soundness requirement: this claim is true, but the operand is more
// than one wrap outside u8's range, where the cast is the uninterpreted truncate_unsigned term.
unsafe fn u32_to_u8_beyond_one_wrap(x: u32) -> u8
//@ req 512 <= x && x < 768;
//@ ens result == x - 512; //~should_fail
{
    x as u8
}

fn main() {}
