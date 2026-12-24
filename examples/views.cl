intent Pick(data[4 @Slot]: 0..100 @Item, index: 0..3 @Slot) -> 0..100 @Item {
    uses [];
    ensures result == data[index];
}
fn pick implements Pick {
    return [data,index] = data[index];
}

intent Relay(items[4 @Slot]: 0..100 @Item, index: 0..3 @Slot) -> 0..100 @Item {
    uses [Pick];
    ensures result == items[index];
}
proc relay implements Relay {
    [items,index,pick] return pick(items,index);
}

intent Local(index: 0..3 @Slot, value: 0..100 @Item) -> 0..100 @Item {
    uses [Relay];
    ensures result == value;
}
proc localPick implements Local {
    [] var cells[4 @Slot]: 0..100 @Item = 0;
    [cells,index,value] cells[index] = value;
    [cells] seal cells;
    [relay,cells,index] return relay(cells,index);
}
