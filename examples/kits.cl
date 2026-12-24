// A small kit uses 2 panels and 5 clips, a large kit 3 panels and 7 clips.
// A production run must account for both inventories. Spare cartons are
// independent of the mix and must be counted for every permitted input.
// Both inventory equations force exactly five trillion kits.
intent Cartons<i64>(small: 0..10000000000000, large: 0..10000000000000,
                    spares: 0..100) -> 5000000000000..5000000000100 {
    uses [];
    requires 2*small + 3*large == 13000000000000 &&
             5*small + 7*large == 31000000000000;
    ensures result == small + large + spares;
}
fn cartons implements Cartons {
    let kits [small,large] = small + large;
    return [kits,spares] = kits + spares;
}
