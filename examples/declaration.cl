// A local declaration stores a source line, a three-bit tag and a name key.
// Confirm the tag and both fields before returning the decoded line.
intent LocalLine<i64>(record: 524288..67658620665855, key: 1..65535,
                     source: 1..129048577) -> 1..129048577 {
    uses [];
    requires record % 65536 == key && record / 65536 % 8 == 4 &&
             record / 65536 / 8 == source;
    ensures result == source;
}
fn localLine implements LocalLine {
    return [record] = record / 65536 / 8;
}
