// Options are unique. Only values 4..7 take an argument.
intent MachineOption(key: string) -> 0..8 {
    uses [];
    ensures result == (key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 : 0);
}
fn mOption implements MachineOption {
    return [key] = key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 : 0;
}
