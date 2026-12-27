// Both former window checks must follow from the shared contract.
// The signed capacity represents local Mac storage. Positive capacities
// cover both frame and heap storage on AMD64 and in the reference front end.
intent SignedWindow<i64>(first: -9223372036854775808..9223372036854775807,
                       last: -9223372036854775808..9223372036854775807,
                       least: -9223372036854775808..9223372036854775807,
                       most: -9223372036854775808..9223372036854775807,
                       capacityLimit: -1048576..1024, limit: -1..1048575) -> 0..1 {
    uses [WindowSource];
    ensures result == (first >= 0 && first < limit+1 && first <= last &&
                       least >= 0 && least <= most && most <= (capacityLimit<0 ? -capacityLimit : capacityLimit) ? 1 : 0);
}
proc signedWindow implements SignedWindow {
    [windowSource,first,last,least,most,capacityLimit,limit] return
        windowSource(first,last,least,most,capacityLimit,limit);
}

intent PositiveWindow<i64>(first: -9223372036854775808..9223372036854775807,
                       last: -9223372036854775808..9223372036854775807,
                       least: -9223372036854775808..9223372036854775807,
                       most: -9223372036854775808..9223372036854775807,
                       capacityLimit: 1..1048576, limit: -1..1048575) -> 0..1 {
    uses [WindowSource];
    ensures result == (first >= 0 && first < limit+1 && first <= last &&
                       least >= 0 && most < capacityLimit+1 && least <= most ? 1 : 0);
}
proc positiveWindow implements PositiveWindow {
    [windowSource,first,last,least,most,capacityLimit,limit] return
        windowSource(first,last,least,most,capacityLimit,limit);
}

// Adjacent half-open slices are disjoint in either direction. Uncertain
// intervals still require the caller to establish a stronger relation.
intent GapAgreement(lowGap: -1048575..1048575, highGap: -1048575..1048575,
                    leftWidth: 1..1024, rightWidth: 1..1024) -> -1..1 {
    uses [SliceGap];
    requires lowGap<=highGap;
    ensures result==(lowGap>=leftWidth || highGap<= -rightWidth ? 1 :
        lowGap> -rightWidth && highGap<leftWidth ? 0 : -1);
}
proc gapAgreement implements GapAgreement {
    [sliceGap,lowGap,highGap,leftWidth,rightWidth] return sliceGap(lowGap,highGap,leftWidth,rightWidth);
}
