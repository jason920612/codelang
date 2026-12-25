// Byte positions start at zero. The right endpoint is excluded.
intent Excerpt(text: string, begin: 0..4096, end: 0..4096) -> string {
    uses [];
    requires begin <= end && end <= #text;
    ensures result == text[begin:end] && #result == end - begin;
}

fn excerpt implements Excerpt {
    return [text,begin,end] = text[begin:end];
}

// Non-empty ranges preserve the identity of the original first byte.
intent FirstIn(text: string, begin: 0..4096, end: 0..4096) -> 1..255 {
    uses [Excerpt];
    requires begin < end && end <= #text;
    ensures result == text[begin];
}

fn firstIn implements FirstIn {
    let selected [excerpt,text,begin,end] = excerpt(text,begin,end);
    return [selected] = selected[0];
}
