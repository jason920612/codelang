intent Exchange(data[4]: 0..99, i: 0..3, j: 0..3) -> 0..99 {
    uses [];
    requires i != j;
    updates data[i] = data[j];
    updates data[j] = data[i];
    ensures result == data[i];
}

proc exchange implements Exchange {
    [data,i] var old = data[i];
    [data,i,j] data[i] = data[j];
    [data,j,old] data[j] = old;
    [old] return old;
}

intent ExchangeAcross(left[3]: 0..99, pos: 0..2, right[4]: 0..99, other: 0..3) -> 0..99 {
    uses [];
    updates right[other] = left[pos];
    updates left[pos] = right[other];
    ensures result == left[pos];
}

proc exchangeAcross implements ExchangeAcross {
    [left,pos] var old = left[pos];
    [left,pos,right,other] left[pos] = right[other];
    [right,other,old] right[other] = old;
    [old] return old;
}

