// Only the two end cells are scratch space. The middle value must
// survive any number of iterations, without a value invariant on it.
intent ReadMarker(rounds: 0..1000000000, marker: 1..9, index: 0..2) -> 0..9 {
    uses [];
    ensures result == (index == 1 ? marker : 0);
}
proc readMarker implements ReadMarker {
    [] var cells[3]: 0..9 = 0;
    [cells,marker] cells[1] = marker;
    [rounds] var left: 0..1000000000 = rounds;
    [left] while (left > 0)
        invariant [left] left >= 0;
        decreases [left] left;
    {
        [cells] cells[0] = 1;
        [cells] cells[2] = 2;
        [left] left = left - 1;
    }
    [cells,index] var saved = cells[index];
    [cells] cells[1] = 0;
    [index] if (index == 1) { [saved] return saved; }
    [] return 0;
}

