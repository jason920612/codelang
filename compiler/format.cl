// All fragments are compiler literals. The name has already passed
// the source or graph identifier check. Keep both components intact.
intent CName(prefix: string, name: string) -> string {
    uses [];
    requires #prefix <= 12 && #name > 0 && #name <= 63;
    ensures result == prefix + name && #result == #prefix + #name && #result <= 75 &&
        result[0:#prefix] == prefix && result[#prefix:#result] == name;
}
proc cname implements CName {
    [prefix,name] return prefix + name;
}

// A single module can expose up to eight array parameters. The
// spelling is shared by declarations, signatures and returned arrays.
intent ArgType(name: string, position: 0..7, digits: string) -> string {
    uses [];
    requires digits == "0123456789" && #name > 0 && #name <= 63;
    ensures result == "struct cl_arg_" + name + "_" + digits[position:position+1] &&
        #result == 14 + #name + 2 && #result <= 79;
}
proc argType implements ArgType {
    [name,position,digits] return "struct cl_arg_" + name + "_" + digits[position:position+1];
}

// The C cache and the exported layout both ignore proof-only units.
// A module lists writable positions separately, ahead of the parameters.
intent LayoutKey<i64>(digits: string, width: 0..1024, asText: 0..1, writes: 0..16, exported: 0..1) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == (exported == 1 ? "" :
        (asText == 1 ? "t" : "") + (writes > 0 ? "!" : "")) +
        (exported == 1 && asText == 1 ? "_t" :
        exported == 0 && width == 0 ? "" :
        (exported == 1 ? "_" : ",[") +
        (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (exported == 1 ? "" : "]")) &&
        #result <= 9;
}
proc layoutKey implements LayoutKey {
    [exported] if (exported == 1) {
        [asText,digits,width,widthText] return asText == 1 ? "_t" : "_" + widthText(digits,width);
    }
    [asText,writes] var tags: string = (asText == 1 ? "t" : "") + (writes == 0 ? "" : "!");
    [width] if (width == 0) { [tags] return tags; }
    [tags,digits,width,widthText] return tags + (",[" + widthText(digits,width) + "]");
}

// Read suffixes from right to left. A run separator (-1) consumes
// one word and stops. Invalid options (-2) never reach the cache.
intent OptionMode(argc: 4..2147483647, flag: string, endRun: 0..1, strictFlag: 0..1,
                  value: 0..65535, preview: 0..1, flags[4]: 0..65535) -> -2..4 {
    uses [];
    ensures result == (endRun == 1 ? -1 : strictFlag == 1 ? 1 : argc < 5 ? 0 :
        flag == "--incremental" ? (value == 0 || flags[1] != 0 || preview == 1 ? -2 : 2) :
        flag == "--require-contracts" ? (value == 0 || flags[2] != 0 ? -2 : 3) :
        flag == "--require-effects" ? (value == 0 || flags[3] != 0 ? -2 : 4) : 0);
}
proc optionMode implements OptionMode {
    [endRun] if (endRun == 1) { [] return -1; }
    [strictFlag] if (strictFlag == 1) { [] return 1; }
    [argc] if (argc < 5) { [] return 0; }
    [flag] if (flag == "--incremental") { [value,flags,preview] return value != 0 && flags[1] == 0 && preview == 0 ? 2 : -2; }
    [flag] if (flag == "--require-contracts") { [value,flags] return value != 0 && flags[2] == 0 ? 3 : -2; }
    [flag] if (flag == "--require-effects") { [value,flags] return value != 0 && flags[3] == 0 ? 4 : -2; }
    [] return 0;
    proof { split argc at 5; }
}

// Layouts 0 through 3 go directly to reportProcs, followed by contracts
// and diagnostics. Context is 6, run is 7, C and module outputs are 8..11.
intent CommandMode(command: string, argc: 3..2147483647, links: 0..1) -> -1..11 {
    uses [];
    ensures result == (command == "context" ?
        (argc == 4 || argc == 5 || (argc == 3 && links == 1) ? 6 : -1) :
        command == "run" ? (argc >= 4 ? 7 : -1) :
        argc == 4 ? (command == "emit-c" ? 8 : command == "emit-module" ? 9 :
            command == "emit-header" ? 10 : command == "emit-parallel" ? 11 : -1) :
        argc != 3 ? -1 : command == "source" ? 0 : command == "graph" ? 1 :
        command == "check" ? 2 : command == "effects" || command == "preview-effects" ? 3 :
        command == "contracts" || command == "preview-contracts" ? 4 : command == "diagnose" ? 5 : -1);
}
proc commandMode implements CommandMode {
    [command] if (command == "context") {
        [argc,links] return argc == 4 || argc == 5 || (links == 1 && argc == 3) ? 6 : -1;
    }
    [command] if (command == "run") { [argc] return argc < 4 ? -1 : 7; }
    [argc] if (argc == 4) {
        [command] return command == "emit-c" ? 8 : command == "emit-module" ? 9 :
            command == "emit-header" ? 10 : command == "emit-parallel" ? 11 : -1;
    }
    [argc] if (argc != 3) { [] return -1; }
    [command] if (command == "check") { [] return 2; }
    [command] if (command == "graph") { [] return 1; }
    [command] if (command == "source") { [] return 0; }
    [command] if (command == "diagnose") { [] return 5; }
    [command] if (command == "effects" || command == "preview-effects") { [] return 3; }
    [command] if (command == "contracts" || command == "preview-contracts") { [] return 4; }
    [] return -1;
}

// The last --links was removed from argc. Keep handles rather than
// copying positional words through the checked 4096-byte string boundary.
intent ContextMode(argc: 3..5, links: 0..1, owner: 0..65535, selectorId: 0..65535,
                   allNames: 1..65535, withLinks: 1..65535) -> -1..2 {
    uses [];
    ensures result == (links == 1 ? (argc == 3 ? 2 :
        owner == allNames || owner == withLinks || (argc == 5 && (selectorId == allNames || selectorId == withLinks)) ? -1 : 1) :
        argc == 5 ? 1 : argc == 4 ? (owner == allNames ? 2 : 0) : -1);
}
proc contextMode implements ContextMode {
    [links] if (links == 1) {
        [argc] if (argc == 3) { [] return 2; }
        [owner,allNames,withLinks] if (owner == allNames || owner == withLinks) { [] return -1; }
        [argc,selectorId,allNames,withLinks] return argc == 5 && (selectorId == allNames || selectorId == withLinks) ? -1 : 1;
    }
    [argc] if (argc == 4) { [owner,allNames] return owner == allNames ? 2 : 0; }
    [argc] return argc == 5 ? 1 : -1;
}
