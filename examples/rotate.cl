// Rotate one position to the right and return the cell that wrapped.
// Every update is relative to the input, before any write occurs.
intent Rotate<i64>(data[4]: -9223372036854775808..9223372036854775807)
    -> -9223372036854775808..9223372036854775807 {
    uses [];
    updates data[0] = data[3];
    updates data[1] = data[0];
    updates data[2] = data[1];
    updates data[3] = data[2];
    ensures result == data[3];
}
proc rotate implements Rotate {
    [data] var saved = data[3];
    [] var i: 0..3 = 3;
    [i] while (i > 0)
        invariant [i] i >= 0;
        decreases [i] i;
    {
        [data,i] data[i] = data[i-1];
        [i] i = i-1;
    }
    [data,saved] data[0] = saved;
    [saved] return saved;
}
