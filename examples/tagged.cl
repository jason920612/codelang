// Check the four-byte tag before slicing the payload. An empty
// payload is valid, including when the tag fills the entire input.
intent Payload(text: string) -> string {
    uses [];
    requires #text >= 4 && text[0:4] == "TXT:";
    ensures result == text[4:#text] && #result == #text - 4;
}

fn payload implements Payload {
    return [text] = text[4:#text];
}
