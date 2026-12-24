intent PairSum(pair[2]: 0..99) -> 0..198 {
    uses [];
    ensures result == pair[0] + pair[1];
}
fn pairSum implements PairSum {
    return [pair] = pair[0] + pair[1];
}

intent SumAt(data[6]: 0..99, start: 0..5) -> 0..198 {
    uses [PairSum];
    requires start + 2 <= 6;
    ensures result == data[start] + data[start+1];
}
fn sumAt implements SumAt {
    return [pairSum,data,start] = pairSum(data[start, 2]);
}

intent SwapPair(pair[2]: 0..99) -> 0..99 {
    uses [];
    updates pair[0] = pair[1];
    updates pair[1] = pair[0];
    ensures result == pair[0];
}
proc swapPair implements SwapPair {
    [pair] var old = pair[0];
    [pair] pair[0] = pair[1];
    [pair,old] pair[1] = old;
    [old] return old;
}

intent SwapAt(data[6]: 0..99, start: 0..4) -> 0..99 {
    uses [SwapPair];
    updates data[start] = data[start+1];
    updates data[start+1] = data[start];
    ensures result == data[start];
}
proc swapAt implements SwapAt {
    [swapPair,data,start] return swapPair(data[start, 2]);
}

