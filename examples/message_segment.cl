// Offsets are relative to the message, even after adding a variable tag.
intent Segment(tag: string, message: string, begin: 0..4096, end: 0..4096) -> string {
    uses [];
    requires #tag + #message <= 4096 && begin <= end && end <= #message;
    ensures result == message[begin:end] && #result == end - begin &&
        (begin == end || result[0] == message[begin]);
}

fn segment implements Segment {
    let joined [tag,message] = tag + message;
    return [joined,tag,begin,end] = joined[#tag+begin:#tag+end];
}

// The same coordinates apply directly when the tag follows the message.
intent PlainSegment(message: string, tag: string, begin: 0..4096, end: 0..4096) -> string {
    uses [];
    requires #message + #tag <= 4096 && begin <= end && end <= #message;
    ensures result == message[begin:end] && #result == end - begin;
}

fn plainSegment implements PlainSegment {
    let joined [message,tag] = message + tag;
    return [joined,begin,end] = joined[begin:end];
}
