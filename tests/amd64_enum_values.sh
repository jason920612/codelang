#!/bin/sh
# Named enum values in contracts, writes and expression graphs in the native AMD64 compiler.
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
sample=examples/task_board.clproj
native "$seed" enums "$sample" > "$work/names"
native "$seed" contracts "$sample" > "$work/contracts"
native "$seed" context "$sample" --links > "$work/links"
grep -Fq '"enumConstants":[{"id":' "$work/links"
grep -Fq '"name":"Phase.Running"' "$work/links"
grep -Fq '"name":"Command.Finish"' "$work/links"
grep -Fq '"name":"Lane.Primary"' "$work/links"
grep -Fq '"calls":["nextPhase"]' "$work/links"
if grep -Fq '"callee":"Phase.' "$work/links"; then exit 1; fi
native "$seed" build "$sample" dispatch -o "$work/board"
native "$seed" build "$sample" dispatch --module Board --separate \
    --require-contracts "$work/contracts" --require-enums "$work/names" -o "$work/batch"
for image in board batch; do
    test "$(native "$work/$image" 0 2 0)" = '0 1 2'
    test "$(native "$work/$image" 1 0 1)" = '1 2 0'
    test "$(native "$work/$image" 2 1 2)" = '2 0 1'
    test "$(native "$work/$image" 2 1 0)" = '2 2 1'
done
app=$work/project.clproj
cp "$sample" "$app"
cp examples/task_rules.cl examples/task_board.cl "$work/"
# Same ordinal, distinct nominal types. Cover contract checks that run
# before general unit checking, as well as lowered writes and return paths.
bad_board() {
    sed "$2" examples/task_board.cl > "$work/task_board.cl"
    reject "$1" build "$app" dispatch --separate -o "$work/rejected"
}
bad_board unit-mismatch '/updates /s/Lane.Primary/Command.Start/'
bad_board unit-mismatch '/updates /s/Phase.Waiting/Command.Start/'
bad_board unit-mismatch '/ensures /s/Lane.Primary/Phase.Waiting/'
bad_board unit-mismatch '/var previous/s/Lane.Primary/Command.Start/'
bad_board unit-mismatch '/board,next/s/Lane.Primary/Command.Start/'
bad_board unit-mismatch 's/nextPhase,previous,command/nextPhase,command/;s/nextPhase(previous/nextPhase(Command.Start/'
bad_board unit-mismatch 's/\[previous\] return previous;/[] return Command.Start;/'
bad_board 'enum-member Absent' '/ensures /s/Lane.Primary/Lane.Absent/'
bad_board 'enum-domain Missing' '/ensures /s/Lane.Primary/Missing.Primary/'
bad_board 'update-index' '/updates /s/Lane.Primary/Lane.Backup/'
bad_board 'update-value' '/updates /s/Phase.Waiting/Phase.Finished/'
bad_board 'missing-dependency board' 's/\[board\] var previous/[] var previous/'
cp examples/task_board.cl "$work/task_board.cl"
sed 's/Phase.Running/Other.Running/g' examples/task_rules.cl > "$work/task_rules.cl"
echo 'enum Other [Waiting, Running, Finished];' >> "$app"
reject unit-mismatch check "$app"
# The same spelling as a string or variable stays independent.
cat > "$work/data.cl" <<'EOF'
intent State(Phase:0..2 @Phase) -> 0..2 @Phase {
    uses [];
    requires Phase!=Phase.Finished;
    ensures result==Phase.Running;
}
fn state implements State {
    let Running [] = Phase.Running;
    return [Running] = Running;
}
intent Label(phase:0..2 @Phase) -> string {
    uses [];
    ensures result==(phase==Phase.Running ? "Phase.Running" : "other");
}
fn label implements Label {
    return [phase] = phase==Phase.Running ? "Phase.Running" : "other";
}
EOF
echo 'project ["data.cl"]; enum Phase [Waiting,Running,Finished];' > "$app"
native "$seed" build "$app" state -o "$work/state"
native "$seed" build "$app" label -o "$work/label"
test "$(native "$work/state" 0)" = 1
test "$(native "$work/label" 1)" = Phase.Running
test "$(native "$work/label" 2)" = other
native "$seed" context "$app" --links > "$work/graph"
grep -Fq '"kind":"requires"' "$work/graph"
grep -Fq '"value":"Phase.Running"' "$work/graph"
test "$(grep -o '"name":"Phase.Running"' "$work/graph" | wc -l)" = 4
sed 's/Phase.Running;/Phase.Running();/g' "$work/data.cl" > "$work/malformed.cl"
echo 'project ["malformed.cl"]; enum Phase [Waiting,Running,Finished];' > "$app"
reject expected check "$app"

# Changing order can change a contract, but a spelling change with
# the same checked value need not cause a new proof or image.
cat > "$work/provider.cl" <<'EOF'
intent Pass(input:0..2 @Phase) -> 0..2 @Phase {
    uses [];
    ensures result==input;
}
fn pass implements Pass { return [input] = input; }
intent Step() -> 0..2 @Phase { uses []; ensures result==Phase.Running; }
fn step implements Step { return [] = Phase.Running; }
EOF
cat > "$work/consumer.cl" <<'EOF'
intent Pick() -> 0..2 @Phase {
    uses [Pass,Step];
    ensures result==Phase.Running;
}
fn pick implements Pick { return [pass,step] = pass(step()); }
EOF
cat > "$work/original" <<'EOF'
project modules [
    A "provider.cl" uses [] exports [pass,step],
    B "consumer.cl" uses [A] exports [pick]
];
enum Phase [Waiting,Running,Finished];
enum Other [Waiting,Finished,Running];
EOF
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
cp "$work/provider.cl" "$work/initial"
for mode in normal separate; do
    if [ "$mode" = normal ]; then set --; else set -- --separate; fi
    cp "$work/original" "$app"
    cp "$work/initial" "$work/provider.cl"
    native "$seed" build "$app" pick "$@" --incremental -o "$work/start" \
        < "$work/request" 2> "$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round 3 0 3 0
    test "$(native "$work/start")" = 1
    sed 's/Waiting,Running,Finished/Waiting,Finished,Running/' "$work/original" > "$app"
    printf '%s\n' "$work/changed" >&3
    round 2 1 2 1
    test "$(native "$work/changed")" = 2
    native "$seed" build "$app" pick "$@" -o "$work/fresh"
    cmp "$work/changed" "$work/fresh"
    sed 's/Phase.Running/2/g' "$work/initial" > "$work/provider.cl"
    printf '%s\n' "$work/equivalent" >&3
    round 0 3 0 3
    cmp "$work/changed" "$work/equivalent"
    sed 's/Phase.Running/Other.Running/g' "$work/initial" > "$work/provider.cl"
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/log"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq unit-mismatch "$work/log"
    test ! -e "$work/rejected"
    rm "$work/start" "$work/changed" "$work/equivalent" "$work/fresh"
done
echo "AMD64 typed enum literal checks passed"
