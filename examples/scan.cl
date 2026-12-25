// The invariant relates the last byte read to the number already visited.
// The empty string takes the zero-iteration path and returns the sentinel 0.
intent ScanLast(text: string) -> 0..255 {
    uses [];
    ensures result == (#text == 0 ? 0 : text[#text - 1]);
}

proc scanLast implements ScanLast {
    [text] var size: 0..4096 = #text;
    [] var i: 0..4096 = 0;
    [] var last: 0..255 = 0;
    [i, size] while (i < size)
        invariant [i, size, last, text] i <= size && last == (i == 0 ? 0 : text[i - 1]);
        decreases [size, i] size - i;
    {
        [text, i] last = text[i];
        [i] i = i + 1;
    }
    [last] return last;
}
