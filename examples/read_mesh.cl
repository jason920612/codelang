// The sample mesh header occupies eight bytes. Format 1 is supported.
// An incomplete header takes precedence over an unknown format.
intent ReadMesh(available:0..65535, format:0..65535, mesh:0..65535) -> ImportResult {
    uses [];
    ensures result==(available<8 ? ImportResult{Truncated:available} :
        format!=1 ? ImportResult{Unsupported:format} : ImportResult{Loaded:mesh});
}
proc readMesh implements ReadMesh {
    [available] if (available<8) {
        [available] return ImportResult{Truncated:available};
    }
    [format] if (format!=1) {
        [format] return ImportResult{Unsupported:format};
    }
    [mesh] return ImportResult{Loaded:mesh};
}
