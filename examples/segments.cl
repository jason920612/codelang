intent CopyPair(dst[2]: 0..99, src[2]: 0..99) -> 0..99 {
    uses [];
    updates dst[0] = src[0];
    updates dst[1] = src[1];
    ensures result == dst[0];
}

proc copyPair implements CopyPair {
    [dst] var saved = dst[0];
    [dst,src] dst[0] = src[0];
    [dst,src] dst[1] = src[1];
    [saved] return saved;
}

intent MovePair(data[6]: 0..99, to: 0..4, from: 0..4) -> 0..99 {
    uses [CopyPair];
    requires to+2 <= from || from+2 <= to;
    updates data[to] = data[from];
    updates data[to+1] = data[from+1];
    ensures result == data[to];
}

proc movePair implements MovePair {
    [copyPair,data,to,from] return copyPair(data[to, 2], data[from, 2]);
}

