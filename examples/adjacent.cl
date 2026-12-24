// Consecutive integers cannot straddle zero without including zero.
intent AdjacentProduct(x: -46340..46340) -> 0..2147441940 {
    uses [];
    ensures result == x * (x - 1);
}

fn adjacentProduct implements AdjacentProduct {
    return [x] = x * (x - 1);
    proof { split x at 1; }
}
