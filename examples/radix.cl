// Store a page and a position in a single number. The contract also
// verifies the inverse, including the very last position in a page.
intent Location(page: 0..1000000, offset: 0..999) -> 0..1000000999 {
    uses [];
    ensures result == page * 1000 + offset &&
            result / 1000 == page && result % 1000 == offset;
}
fn location implements Location {
    return [page,offset] = page * 1000 + offset;
}

// The same signed division is used by the interpreter and C11 output.
// Carry the remainder with the sign of the dividend.
intent Rebuild<i64>(value: -9223372036854775808..9223372036854775807,
        width: 1..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == value;
}
fn rebuild implements Rebuild {
    let chunks [value,width] = value / width;
    let rest [value,width] = value % width;
    return [chunks,width,rest] = chunks * width + rest;
}

