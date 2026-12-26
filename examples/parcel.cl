intent Receive(item:Parcel, shelf:Shelf) -> 0..50 @Pieces {
    uses [Available];
    requires shelf.stock[Bin.Front]<=50;
    updates shelf.stock[Bin.Front] = shelf.stock[Bin.Front]+(item.label=="" ? 0 : item.units);
    ensures result==(item.label=="" ? 0 : item.units);
}
proc receive implements Receive {
    [available,item.label,item.units] var accepted:0..50 @Pieces = available(Parcel{item});
    [shelf.stock,accepted] shelf.stock[Bin.Front] = shelf.stock[Bin.Front]+accepted;
    [accepted] return accepted;
}
