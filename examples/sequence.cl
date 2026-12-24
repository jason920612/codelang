// Small standalone example of a verified predicate used by an IO procedure.
intent AtLeastThree(x: 0..100) -> 0..1 {
    uses [];
    ensures result == (x >= 3 ? 1 : 0);
}
fn selected implements AtLeastThree {
    return [x] = x >= 3 ? 1 : 0;
}

buffer values[4];
unverified proc main() uses [values,selected,num,put] {
    [] var i = 0;
    [] var total = 0;
    [i] while (i < 4) {
        [values,i] values[i] = i + 1;
        [selected,values,i] if (selected(values[i])) {
            [total,values,i] total = total + values[i];
        }
        [i] i = i + 1;
    }
    [num,total] num(total);
    [put] put("\n");
    [] return 0;
}
