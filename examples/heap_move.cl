// Ownership moves without a second allocation. The second move also
// carries the seal, so frozen can be read or released but not modified.
intent Transfer(n: 1..1048576, item: 0..100) -> 0..100 {
    uses [];
    ensures result == item;
}
proc transfer implements Transfer {
    [n] var initial[heap n]: 0..100 = 0;
    [initial,n,item] initial[n-1] = item;
    [initial,n] var owned[move n]: 0..100 = initial;
    [owned,n,item] assert owned[n-1] == item;
    [owned] seal owned;
    [owned,n] var frozen[move n]: 0..100 = owned;
    [frozen,n] var saved = frozen[n-1];
    [frozen] release frozen;
    [saved] return saved;
}

// Whether the two indices coincide is unknown. The read snapshot
// still belongs to the same allocation after a move.
intent Preserve(n: 2..10000, index: 0..9999, other: 0..9999) -> 0..0 {
    uses [];
    requires index<n && other<n;
    ensures result==0;
}
proc preserve implements Preserve {
    [n] var tree[heap n]: 0..100 = 0;
    [tree,other] tree[other] = 15;
    [tree,index] var before = tree[index];
    [tree,n] var adopted[move n]: 0..100 = tree;
    [before,adopted,index] assert adopted[index] == before;
    [] return 0;
}
