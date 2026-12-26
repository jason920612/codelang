// Any output within this absolute tolerance is permitted. Callers may
// rely on the band alone. The implementation picks a small positive shift.
intent Approx<i64>(x:-1.0..1.0) -> -2.0..2.0 {
    uses [];
    allows result-x>=-0.001 && result-x<=0.001;
}
fn approx implements Approx {
    return [x] = x+0.0009;
}
