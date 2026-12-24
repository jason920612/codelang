// Split six billion items into two groups. Count pairs with one item
// from each group. The two groups cannot both have six billion items.
intent CrossPairs<i64>(left: 0..6000000000) -> 0..9000000000000000000 {
    uses [];
    ensures result == left * (6000000000 - left);
}

fn crossPairs implements CrossPairs {
    let right [left] = 6000000000 - left;
    return [left,right] = right * left;
}
