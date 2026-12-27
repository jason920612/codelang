// An external provider supplies two independent coefficients.
// The result is proved for every accepted pair, without relying
// on a host claim that the coefficients sum to one.
intent WeightedPoint<i64>(p:Point,weights[2]:0.0..1.0) -> -200.0..200.0 {
    uses [];
    requires p.x<=p.y;
    ensures result==p.x*weights[0]+p.y*weights[1];
}
fn weightedPoint implements WeightedPoint {
    return [p.x,p.y,weights] = p.x*weights[0]+p.y*weights[1];
}
