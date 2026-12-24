intent Speed(distance: 0..1000 @Meter, duration: 1..60 @Second) -> 0..1000 @Meter/Second {
    uses [];
    ensures result == distance / duration;
}
fn speed implements Speed {
    return [distance,duration] = distance / duration;
}

intent Distance(rate: 0..100 @Meter/Second, duration: 0..60 @Second) -> 0..6000 @Meter {
    uses [];
    ensures result == rate * duration;
}
fn distanceFor implements Distance {
    return [rate,duration] = rate * duration;
}

intent Area(width: 0..10 @Meter, height: 0..10 @Meter) -> 0..100 @Meter*Meter {
    uses [];
    ensures result == width * height;
}
fn area implements Area {
    return [width,height] = width * height;
}
