// Event timestamps and readings come from independent sources.
// Return the elapsed time for a matching pair spanning the boundary.
intent Elapsed<i64>(start: 0..9223372036854775807, finish: 0..9223372036854775807,
    first: 0..9223372036854775807, last: 0..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result == (start == first && finish == last && first < 51 && last > 49 ? finish-start : 0);
}
proc elapsed implements Elapsed {
    [start,finish,first,last] if (start == first && finish == last && first < 51 && last > 49) {
        [start,finish] return finish-start;
    }
    [] return 0;
}
