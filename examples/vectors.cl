// A slice on the left names the lanes of a vector statement. It stands for
// one statement per lane, in order, so each lane has its own proof. On
// AMD64 adjacent binary64 lanes run as packed SSE2 operations.
intent Axpy<i64>(k: -8.0..8.0, x[4]: -100.0..100.0, y[4]: -100.0..100.0, out[4]: -900.0..900.0) -> 0..0 {
    uses [];
    updates out[0] = k * x[0] + y[0];
    updates out[1] = k * x[1] + y[1];
    updates out[2] = k * x[2] + y[2];
    updates out[3] = k * x[3] + y[3];
    ensures result == 0;
}
proc axpy implements Axpy {
    [out,k,x,y] out[0, 4] = k * x[0, 4] + y[0, 4];
    [] return 0;
}

// A scalar target folds the lanes from left to right.
intent Dot<i64>(x[4]: -100.0..100.0, y[4]: -100.0..100.0) -> -40000.0..40000.0 {
    uses [];
    ensures result == (((0.0 + x[0] * y[0]) + x[1] * y[1]) + x[2] * y[2]) + x[3] * y[3];
}
proc dot implements Dot {
    [] var total: -40000.0..40000.0 = 0.0;
    [total,x,y] total = total + x[0, 4] * y[0, 4];
    [total] return total;
}

// Lanes also apply to integers. Each result must stay in the element range.
intent Halve<i64>(v[4]: -1000..1000) -> 0..0 {
    uses [];
    updates v[0] = v[0] / 2;
    updates v[1] = v[1] / 2;
    updates v[2] = v[2] / 2;
    updates v[3] = v[3] / 2;
    ensures result == 0;
}
proc halve implements Halve {
    [v] v[0, 4] = v[0, 4] / 2;
    [] return 0;
}

// An update in place reads each lane before it is written.
intent Decay<i64>(v[4]: -1024.0..1024.0, rate: 0.0..1.0) -> 0..0 {
    uses [];
    updates v[0] = v[0] * rate;
    updates v[1] = v[1] * rate;
    updates v[2] = v[2] * rate;
    updates v[3] = v[3] * rate;
    ensures result == 0;
}
proc decay implements Decay {
    [v,rate] v[0, 4] = v[0, 4] * rate;
    [] return 0;
}
