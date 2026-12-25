// Every byte of the prefix survives. Only a nonempty suffix
// makes the new string strictly greater in byte order.
intent Extend(prefix: string, suffix: string) -> string {
    uses [];
    requires #prefix + #suffix <= 4096;
    ensures result == prefix + suffix && result >= prefix &&
        (#suffix == 0 ? result == prefix : prefix < result);
}

fn extend implements Extend {
    return [prefix,suffix] = prefix + suffix;
}
