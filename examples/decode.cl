// Dispatch a decoded header to the result handler. Construct exactly
// one tagged value and account for its result on every path.
intent Decode(kind:0..2 @Outcome, data:0..65535) -> -131072..65535 {
    uses [Import];
    ensures result==(kind==Outcome.Loaded ? data :
        kind==Outcome.Truncated ? -1-data : -65537-data);
}
proc decode implements Decode {
    [kind] if (kind==Outcome.Loaded) {
        [importResult,data] return importResult(ImportResult{Loaded:data});
    }
    [kind] if (kind==Outcome.Truncated) {
        [importResult,data] return importResult(ImportResult{Truncated:data});
    }
    [importResult,data] return importResult(ImportResult{Unsupported:data});
}
