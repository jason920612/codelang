// Counts and shelf IDs occupy identical ranges. A wrong ID is still a
// type error even when it would be a legal in-bounds integer.
intent Double(packs: 0..7 @Packs) -> 0..14 @Packs {
    uses [];
    ensures result == packs + packs;
}
fn twice implements Double {
    let total @Packs [packs] = packs * 2;
    return [total] = total;
}

intent OnShelf(shelf: 0..7 @Shelf, packs: 0..7 @Packs) -> 0..14 @Packs {
    uses [Double];
    ensures result == packs + packs;
}
proc onShelf implements OnShelf {
    [] var inventory[8 @Shelf]: 0..14 @Packs = 0;
    [inventory,shelf,twice,packs] inventory[shelf] = twice(packs);
    [inventory] seal inventory;
    [inventory,shelf] var amount: 0..14 @Packs = inventory[shelf];
    [inventory] release inventory;
    [amount] return amount;
}
