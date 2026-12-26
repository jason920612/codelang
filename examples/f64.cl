// Binary64 values are ranges with a point in both endpoints. Every result
// is rounded to nearest, ties to even, and proved finite at compile time.
intent Mix<i64>(a: -10.0..10.0, b: -10.0..10.0, t: 0.0..1.0) -> -10.000000000000002..10.000000000000002 {
    uses [];
    ensures result == a + (b - a) * t;
}
fn mix implements Mix {
    let span [a,b] = b - a;
    return [a,span,t] = a + span * t;
}

// f64 is the whole finite range. Comparisons order the numbers.
intent Clamp<i64>(x: f64) -> 0.0..1.0 {
    uses [];
    ensures result == (x < 0.0 ? 0.0 : x > 1.0 ? 1.0 : x);
}
fn clamp implements Clamp {
    return [x] = x < 0.0 ? 0.0 : x > 1.0 ? 1.0 : x;
}

// Units follow the same rules as integers. The divisor range excludes zero.
intent Speed<i64>(distance: 0.0..1.0e6 @Meter, duration: 0.001..3600.0 @Second) -> 0.0..1.0e9 @Meter/Second {
    uses [];
    ensures result == distance / duration;
}
fn speed implements Speed {
    return [distance,duration] = distance / duration;
}

// The prover evaluates constants with the same rounding as the machine.
intent Tenths<i64>() -> 0.30000000000000004..0.30000000000000004 {
    uses [];
    ensures result == 0.1 + 0.2;
}
fn tenths implements Tenths {
    return [] = 0.1 + 0.2;
}
