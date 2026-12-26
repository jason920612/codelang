#!/bin/sh
# Named nominal domains and incremental string dispatch in the native AMD64 compiler.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    message=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2>"$work/log" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$message" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected $message, got exit $status" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
sample=examples/phase.clproj
native "$seed" enums "$sample" | cmp - examples/phase.enums.json
native "$seed" build "$sample" advance --require-enums examples/phase.enums.json -o "$work/advance"
for x in 0 1 2; do
    test "$(native "$work/advance" "$x")" = "$((x==0 ? 1 : 2))"
done
native "$seed" context "$sample" advance phase --links > "$work/links"
test "$(grep -o '"kind":"assert"' "$work/links" | wc -l)" = 3
reject enum-manifest-required graph "$sample"
reject enum-manifest-required source "$sample"
echo '{"enums":[]}' > "$work/none"
native "$seed" enums examples/checkout.cl | cmp - "$work/none"
reject enum-mismatch check "$sample" --require-enums "$work/none"
cp examples/phase.cl "$work/phase.cl"
app=$work/app.clproj
sed '/^enums /d' "$sample" > "$app"
bad_arm() {
    sed "$2" examples/phase.cl > "$work/phase.cl"
    reject "$1" build "$app" advance -o "$work/rejected"
}
bad_arm 'match-gap phase expected Running' '/Phase.Running /d'
reject match-gap diagnose "$app"
grep -Fq '"detail":"phase expected Running"' "$work/out"
bad_arm 'match-gap phase expected Finished' '/Phase.Finished /d'
bad_arm 'match-overlap phase expected Running' 's/Phase.Running /Waiting /'
bad_arm 'match-member Unknown' 's/Phase.Running /Phase.Unknown /'
bad_arm 'match-domain Other' 's/Phase.Waiting /Other.Waiting /'
bad_arm expected-name 's/Phase.Waiting /0 /'
bad_arm enum-range 's/phase:0\.\.2/phase:1..2/'
bad_arm enum-range 's/-> 0\.\.2/-> 0..3/'
bad_arm missing-dependency 's/\[phase\] return/[] return/'
bad_arm proof-required 's/Phase.Finished .*/Phase.Finished { [] return 0; }/'
cp examples/phase.cl "$work/phase.cl"
bad_manifest() {
    sed -e '/^enums /d' -e "$2" "$sample" > "$app"
    reject "$1" check "$app"
}
bad_manifest 'duplicate-enum Phase' '/^enum /p'
bad_manifest 'empty-enum Phase' 's/\[Waiting.*\]/[]/'
bad_manifest 'duplicate Running' 's/Waiting/Running/'
bad_manifest 'reserved proof' 's/Waiting/proof/'
bad_manifest 'enum-range Phase' 's/Running, /Running, Added, /'
# A qualified tag named proof must not be mistaken for a proof block.
sed -e '/^enums /d' -e 's/Phase/proof/g' "$sample" > "$app"
sed -e 's/Phase/proof/g' -e 's/proof.Waiting  /Waiting..proof.Running /' \
    -e '/^    proof.Running /d' examples/phase.cl > "$work/phase.cl"
native "$seed" build "$app" advance -o "$work/proof"
test "$(native "$work/proof" 1)" = 2
# The last qualified arm of a large list exercises indexed lookup.
cat > "$work/phase.cl" <<'EOF'
intent Last(token:0..11 @Code) -> 0..1 {
    uses [];
    ensures result==(token==11 ? 1 : 0);
}
match last implements Last {
    [token]
    A..Code.K { [] return 0; }
    Code.L { [] return 1; }
    proof { split token at 5; }
}
EOF
cat > "$app" <<'EOF'
project ["phase.cl"];
enum Other [L,K,J,I,H,G,F,E,D,C,B,A];
enum Code [A,B,C,D,E,F,G,H,I,J,K,L];
EOF
native "$seed" build "$app" last -o "$work/last"
test "$(native "$work/last" 10)" = 0
test "$(native "$work/last" 11)" = 1
native "$seed" enums "$app" > "$work/list"
grep -Fq '"name":"Other","members":["L","K"' "$work/list"
grep -Fq '"name":"Code","members":["A","B"' "$work/list"
sed 's/Code.K/Code.Unknown/' "$work/phase.cl" > "$work/bad"
mv "$work/bad" "$work/phase.cl"
reject 'match-member Unknown' check "$app"
# A status declaration is checked against the actual six stdin codes.
sed 's/^    0 {/    Line {/; s/^    1 {/    End {/; s/^    2 {/    Partial {/;
    s/^    3 {/    Invalid {/; s/^    4 {/    TooLong {/; s/^    5 {/    ReadError {/' \
    examples/input_result.cl > "$work/input_result.cl"
cp examples/input_result.clproj "$app"
echo 'enum InputStatus [Line, End, Partial, Invalid, TooLong, ReadError];' >> "$app"
native "$seed" build "$app" inputResult -o "$work/named-events"
native "$seed" build examples/input_result.clproj inputResult -o "$work/wire-events"
cmp "$work/named-events" "$work/wire-events"
printf 'yes\n\n' | native "$work/named-events" > "$work/result"
printf 'yes\nempty\nend\n' | cmp - "$work/result"
sed 's/Line, End/End, Line/' "$app" > "$work/bad.clproj"
reject 'event-enum Line' build "$work/bad.clproj" inputResult -o "$work/rejected"

# Source export preserves the proof shape, but the relative offsets of
# strings in a balanced match and in its expanded proc need not agree.
cat > "$work/color.cl" <<'EOF'
intent Describe(status:0..3 @Color,value:string) -> string {
    uses [];
    ensures result==(status==2 ? "B" : value);
}
match describe implements Describe {
    [status]
    Red { [value] return value; }
    Color.Green { [value] return value; }
    Blue { [] assert "Z"=="Z" && 1==1; [] return "B"; }
    White { [value] return value; }
}
EOF
sed 's/^    Red /    0 /;s/^    Color.Green /    1 /;s/^    Blue /    2 /;s/^    White /    3 /' "$work/color.cl" > "$work/numeric.cl"
native "$seed" source "$work/numeric.cl" > "$work/lowered.cl"
echo 'project modules [ App "case.cl" uses [] exports [describe] ];' > "$work/plain"
cat "$work/plain" > "$work/named"
echo 'enum Color [Red,Green,Blue,White];' >> "$work/named"
mkfifo "$work/request" "$work/reply"
round() {
    while IFS= read -r line <&4; do
        case "$line" in
          native*) test "$line" = "native compiled=$1 code_hits=$2" || { echo "$line" >&2; return 1; } ;;
          incremental*) case "$line" in "incremental verified=$3 proof_hits=$4 "*) return 0 ;; esac
              echo "$line" >&2; return 1 ;;
          *) echo "$line" >&2 ;;
        esac
    done
    return 1
}
app=$work/app.clproj
for mode in plain named; do
    cp "$work/$mode" "$app"
    if [ "$mode" = plain ]; then input=$work/numeric.cl; separate=
    else input=$work/color.cl; separate=--separate; fi
    cp "$input" "$work/case.cl"
    native "$seed" build "$app" describe $separate --incremental -o "$work/start" \
        < "$work/request" 2> "$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round 1 0 1 0
    cp "$work/lowered.cl" "$work/case.cl"
    printf '%s\n' "$work/proc" >&3
    round 1 0 0 1
    cp "$input" "$work/case.cl"
    printf '%s\n' "$work/match" >&3
    round 1 0 0 1
    printf '%s\n' "$work/reuse" >&3
    round 0 1 0 1
    exec 3>&- 4<&-
    wait "$pid"
    for output in start proc match reuse; do
        cmp "$work/start" "$work/$output"
        test "$(native "$work/$output" 2 abc)" = B
        test "$(native "$work/$output" 1 abc)" = abc
    done
    rm "$work/start" "$work/proc" "$work/match" "$work/reuse"
done

# A renamed interior member of a grouped arm leaves the proof unchanged.
# Both explicit and manifest locks must reject it even in a warm session.
cat > "$work/case.cl" <<'EOF'
intent Describe(status:0..3 @Color) -> 0..3 @Color {
    uses [];
    ensures result==status;
}
match describe implements Describe {
    [status]
    Red..White { [status] return status; }
}
EOF
cp "$work/named" "$app"
native "$seed" enums "$app" --module App --separate > "$work/lock.json"
native "$seed" modules "$app" --separate > "$work/modules"
for mode in requested declared; do
    cp "$work/named" "$app"
    set -- --separate --module App --require-modules "$work/modules"
    if [ "$mode" = requested ]; then
        set -- "$@" --require-enums "$work/lock.json"
    else
        echo 'enums "lock.json";' >> "$app"
        reject enum-mismatch modules "$app" --require-enums "$work/none" --separate
        test ! -s "$work/out"
    fi
    native "$seed" build "$app" describe "$@" --incremental -o "$work/start" \
        < "$work/request" 2> "$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round 1 0 1 0
    sed 's/Green,Blue/Blue,Green/' "$app" > "$work/new"
    mv "$work/new" "$app"
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/log"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq 'enum-mismatch' "$work/log"
    test ! -e "$work/rejected"
    rm "$work/start"
done
reject enum-mismatch enums "$app"
test ! -s "$work/out"
native "$seed" preview-enums "$app" --separate > "$work/candidate" 2> "$work/log"
grep -Fq 'candidate only' "$work/log"
grep -Fq '"Blue","Green"' "$work/candidate"
reject enum-mismatch preview-enums "$app" --require-enums "$work/lock.json"
reject enum-mismatch check "$app" --require-enums "$work/candidate"

echo "AMD64 named enum checks passed"
