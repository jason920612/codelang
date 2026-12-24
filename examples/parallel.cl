// Two independent totals, then two independent adjustments.
// Declaration order is intentionally different from execution order.
intent Combined(x: 0..100, y: 0..100) -> 0..500 {
    uses [];
    ensures result == x * 3 + y * 2;
}
fn combined implements Combined {
    let a [partX,x] = partX + x;
    let b [partY,y] = partY + y;
    let partX [x] = x + x;
    let partY [y] = y;
    return [a,b] = a + b;
}
