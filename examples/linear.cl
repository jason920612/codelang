// The implementation factors out 2. Each intermediate must fit i32.
intent TwiceSum(x: -500000000..500000000, y: -500000000..500000000) -> -2000000000..2000000000 {
    uses [];
    ensures result == 2 * x + 2 * y;
}

fn twice implements TwiceSum {
    let sum [x,y] = x + y;
    return [sum] = 2 * sum;
}
