// The observable result is the old element and one new value in the array.
intent Replace(position: 0..3 @Slot, data[4 @Slot]: 0..100 @Count, value: 0..100 @Count) -> 0..100 @Count {
    uses [];
    updates data[position] = value;
    ensures result == data[position];
}
proc replace implements Replace {
    [data,position] var old: 0..100 @Count = data[position];
    [data,position,value] data[position] = value;
    [old] return old;
}

intent Forward(data[4 @Slot]: 0..100 @Count, position: 0..3 @Slot, value: 0..100 @Count) -> 0..100 @Count {
    uses [Replace];
    updates data[position] = value;
    ensures result == data[position];
}
proc forward implements Forward {
    [replace,position,data,value] return replace(position,data,value);
}

intent LocalUpdate(position: 0..3 @Slot, initial: 0..100 @Count, value: 0..100 @Count) -> 0..200 @Count {
    uses [Forward];
    ensures result == initial + value;
}
proc localUpdate implements LocalUpdate {
    [] var cells[4 @Slot]: 0..100 @Count = 0;
    [cells,position,initial] cells[position] = initial;
    [forward,cells,position,value] var old: 0..100 @Count = forward(cells,position,value);
    [cells] seal cells;
    [old,cells,position] return old + cells[position];
}
