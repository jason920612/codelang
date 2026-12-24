// Consume items only when the requested slot exists and has enough stock.
// At an external boundary the guard runs before any update.
intent Take(stock[4 @Slot]: 0..1000000 @Item, position: 0..4 @Slot,
            quantity: 1..1000000 @Item) -> 0..999999 @Item {
    uses [];
    requires position < 4 && stock[position] >= quantity;
    updates stock[position] = stock[position] - quantity;
    ensures result == stock[position] - quantity;
}
proc take implements Take {
    [stock,position,quantity] stock[position] = stock[position] - quantity;
    [stock,position] return stock[position];
}

// The second call must establish its own guard in the updated state.
intent TwoOrders(initial: 0..1000000 @Item, first: 1..1000000 @Item,
                 second: 1..1000000 @Item) -> 0..999998 @Item {
    uses [Take];
    requires initial >= first + second;
    ensures result == initial - (first + second);
}
proc twoOrders implements TwoOrders {
    [] var stock[4 @Slot]: 0..1000000 @Item = 0;
    [stock,initial] stock[0] = initial;
    [take,stock,first] var remaining: 0..999999 @Item = take(stock,0,first);
    [remaining,second] assert remaining >= second;
    [take,stock,second] return take(stock,0,second);
}
