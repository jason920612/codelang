// Find the first matching identifier, or return -1 if absent.
intent Lookup(key: 0..65535, names[12]: 1..65535) -> -1..11 {
    uses [];
    ensures result == (
        key == names[0] ? 0 :
        key == names[1] ? 1 :
        key == names[2] ? 2 :
        key == names[3] ? 3 :
        key == names[4] ? 4 :
        key == names[5] ? 5 :
        key == names[6] ? 6 :
        key == names[7] ? 7 :
        key == names[8] ? 8 :
        key == names[9] ? 9 :
        key == names[10] ? 10 :
        key == names[11] ? 11 : -1);
}
proc lookup implements Lookup {
    [key,names] if (key == names[0]) { [] return 0; }
    [key,names] if (key == names[1]) { [] return 1; }
    [key,names] if (key == names[2]) { [] return 2; }
    [key,names] if (key == names[3]) { [] return 3; }
    [key,names] if (key == names[4]) { [] return 4; }
    [key,names] if (key == names[5]) { [] return 5; }
    [key,names] if (key == names[6]) { [] return 6; }
    [key,names] if (key == names[7]) { [] return 7; }
    [key,names] if (key == names[8]) { [] return 8; }
    [key,names] if (key == names[9]) { [] return 9; }
    [key,names] if (key == names[10]) { [] return 10; }
    [key,names] if (key == names[11]) { [] return 11; }
    [] return -1;
}
