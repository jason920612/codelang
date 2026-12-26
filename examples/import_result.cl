// Mesh identifiers are non-negative. Each failure occupies its own
// disjoint interval so the caller can recover both the reason and value.
intent Import(item:ImportResult) -> -131072..65535 {
    uses [];
    ensures result==(item.tag==Outcome.Loaded ? item.value :
        item.tag==Outcome.Truncated ? -1-item.value : -65537-item.value);
}
match importResult implements Import {
    [item.tag] payload [item.value]
    Loaded { [item.Loaded.mesh] return item.Loaded.mesh; }
    Truncated { [item.Truncated.offset] return -1-item.Truncated.offset; }
    Unsupported { [item.Unsupported.format] return -65537-item.Unsupported.format; }
}
