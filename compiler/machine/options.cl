// Options are unique. Values 1..3 are switches and 4..7 take one argument.
intent MachineOption(key: string) -> 0..7 {
    uses [];
    ensures result == (key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : 0);
}
fn mOption implements MachineOption {
    return [key] = key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : 0;
}
