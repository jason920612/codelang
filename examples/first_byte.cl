// A lexicographic comparison with the empty string proves the
// existence of the first byte. Capture the length before branching.
intent FirstOrZero(text: string) -> 0..255 {
    uses [];
    ensures result == (#text == 0 ? 0 : text[0]);
}
proc firstOrZero implements FirstOrZero {
    [text] var n: 0..4096 = #text;
    [text] if (text > "") {
        [n] assert n > 0;
        [text] return text[0];
    }
    [n] assert n == 0;
    [] return 0;
}
