// Each box receives a base quantity and a bonus. The contract fixes the
// per-box answer indirectly, through the quantity in the entire batch.
intent PerBox<i64>(base: 0..100000000000000000 @Item, bonus: 0..100 @Item,
                   boxes: 0..90) -> 0..100000000000000100 @Item {
    uses [];
    requires boxes > 0;
    ensures result * boxes == boxes * (base + bonus);
}
fn perBox implements PerBox {
    return [base,bonus] = base + bonus;
}

// The caller only knows the public contract. The count is positive so
// the same per-box value is recovered without opening the function body.
intent Batch<i64>(base: 0..100000000000000000 @Item, bonus: 0..100 @Item,
                  boxes: 1..90) -> 0..9000000000000009000 @Item {
    uses [PerBox];
    ensures result == (base + bonus) * boxes;
}
fn batch implements Batch {
    let quantity [perBox,base,bonus,boxes] = perBox(base,bonus,boxes);
    return [quantity,boxes] = quantity * boxes;
}

