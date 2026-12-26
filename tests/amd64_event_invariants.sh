#!/bin/sh
# Induction, dependency binding and cross-module returns. The compiler
# and generated programs run with no tools on their search path.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    diagnostic=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$diagnostic" "$work/errors"; then
        cat "$work/errors" >&2
        echo "Expected $diagnostic, got status $status" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
bad_start() {
    status=0
    native "$@" </dev/null > "$work/out" || status=$?
    test "$status" = 2
    test ! -s "$work/out"
}

sample=examples/delivery.clproj
native "$seed" events "$sample" > "$work/report"
grep -Fq '"handler":"delivery","input":{"source":"stdin","parameter":"event"},"output":{"sink":"stdout","value":"result"},"invariant":["pending","completed"]' "$work/report"
grep -Fq '"updates":["completed","pending"]' "$work/report"
grep -Fq '"contract":{"fn":"delivery","intent":"Delivery"' "$work/report"
native "$seed" build "$sample" delivery --require-events "$work/report" -o "$work/delivery"
printf 'start\nretry\nack\nack\nstart\nack\n' | native "$work/delivery" 999999 0 > "$work/out"
printf '999999\n999999\n1000000\n1000000\n1000000\n1000000\n' | cmp - "$work/out"
bad_start "$work/delivery" 1000000 1
native "$seed" build examples/delivery.cl delivery --events -o "$work/ordinary"
native "$work/ordinary" 1000000 1 </dev/null > "$work/out"
test ! -s "$work/out"
reject expected-events build examples/delivery.cl delivery --events --require-events "$work/report" -o "$work/rejected"
reject expected-events events examples/delivery.cl
reject event-manifest-required graph "$sample"
reject event-manifest-required source "$sample"
reject event-entry build "$sample" other -o "$work/rejected"

project=$work/stream.clproj
cp examples/delivery.cl examples/strings.cl "$work"
cat > "$project" <<'EOF'
project ["strings.cl"];
events welcome(name) reads [stdin] writes [stdout] invariant [];
EOF
native "$seed" build "$project" welcome -o "$work/welcome"
printf 'hi\n\n' | native "$work/welcome" > "$work/out"
printf 'hi\nGuest\n' | cmp - "$work/out"
reject event-mismatch check "$project" --require-events "$work/report"
cp "$sample" "$project"
sed 's/1000000/1000001/g' examples/delivery.cl > "$work/delivery.cl"
reject event-mismatch build "$project" delivery --require-events "$work/report" -o "$work/rejected"
cp examples/delivery.cl "$work"
change() { sed "$1" "$sample" > "$project"; }
change 's/(event)/(completed)/'
reject event-parameter check "$project"
change 's/pending,completed/completed/'
reject 'missing-dependency pending' check "$project"
change 's/pending,completed/pending,completed,other/'
reject 'unused-dependency other' check "$project"
change 's/pending,completed/pending,completed,pending/'
reject 'duplicate pending' check "$project"
change 's/reads \[stdin\]/reads [stdout]/'
reject stdin check "$project"
change 's/writes \[stdout\]/writes [stdin]/'
reject stdout check "$project"
change '2p'
reject duplicate-policy check "$project"

# Even a read buried in a subscript or a short-circuit branch would
# make the initial state depend on an event that has not arrived.
cat > "$work/lookup.cl" <<'EOF'
intent Lookup(data[2]:0..1, event:0..1) -> 0..1 {
    uses [];
    requires data[0]==1 || data[event]==0;
    ensures result==event;
}
fn lookup implements Lookup { return [event] = event; }
EOF
cat > "$project" <<'EOF'
project ["lookup.cl"];
events lookup(event) reads [stdin] writes [stdout] invariant [data,event];
EOF
reject event-input-invariant check "$project"
sed 's/data\[0\]==1 || data\[event\]==0/data[0]==1 || data[1]==0/' "$work/lookup.cl" > "$work/fixed.cl"
sed -e 's/lookup.cl/fixed.cl/' -e 's/data,event/data/' "$project" > "$work/fixed.clproj"
native "$seed" build "$work/fixed.clproj" lookup -o "$work/lookup"
bad_start "$work/lookup" 0 1
printf '1\n0\n' | native "$work/lookup" 1 1 > "$work/out"
printf '1\n0\n' | cmp - "$work/out"

# Both functions satisfy their single-call contracts. Returning directly
# from a writer must still prove the caller's invariant on updated cells.
cat > "$work/store.cl" <<'EOF'
intent Store(cell[1]:0..2, value:0..2) -> 0..2 {
    uses [];
    updates cell[0] = value;
    ensures result==value;
}
proc store implements Store {
    [cell,value] cell[0] = value;
    [value] return value;
}
EOF
cat > "$work/app.cl" <<'EOF'
intent Next(cell[1]:0..2, event:0..2) -> 0..2 {
    uses [Store];
    requires cell[0]<2;
    updates cell[0] = event;
    ensures result==event;
}
proc next implements Next {
    [store,cell,event] return store(cell,event);
}
EOF
cat > "$work/plain" <<'EOF'
project modules [
    Storage "store.cl" uses [] exports [store],
    App "app.cl" uses [Storage] exports [next]
];
EOF
cp "$work/plain" "$project"
policy='events next(event) reads [stdin] writes [stdout] invariant [cell];'
native "$seed" check "$project" > "$work/out"
printf '%s\n' "$policy" >> "$project"
reject 'event-invariant Next' check "$project"
reject 'event-invariant Next' build "$project" next --separate -o "$work/rejected"
reject event-entry check "$project" --module Storage

# One returning branch alone breaks the invariant, through a translated
# slice.
cat > "$work/branch.cl" <<'EOF'
intent Choose(cell[2]:0..2, event:0..2) -> 0..2 {
    uses [Store];
    requires cell[1]<2;
    updates cell[1] = event;
    ensures result==event;
}
proc choose implements Choose {
    [event] if (event==2) {
        [store,cell,event] return store(cell[1,1],event);
    }
    [cell,event] cell[1] = event;
    [event] return event;
}
EOF
sed -e 's/app.cl/branch.cl/' -e 's/next/choose/g' "$project" > "$work/branch.clproj"
reject 'event-invariant Choose' check "$work/branch.clproj" --separate

# A manifest change alone must invalidate the handler's weaker proof.
# The provider keeps its old interface and proof. Fail before publication.
cp "$work/plain" "$project"
mkfifo "$work/request" "$work/log"
begin_round() {
    target=$1
    shift
    native "$seed" build "$project" next --separate --incremental "$@" \
        -o "$work/$target" < "$work/request" 2> "$work/log" &
    pid=$!
    exec 3> "$work/request" 4< "$work/log"
    while IFS= read -r line <&4; do
        case $line in incremental*) break ;; esac
    done
    case $line in 'incremental verified=2 proof_hits=0 '*) ;; *) exit 1 ;; esac
}
reject_next() {
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/errors"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    test ! -e "$work/rejected"
}
begin_round first
printf '%s\n' "$policy" >> "$project"
reject_next
grep -Fxq 'verify next' "$work/errors"
if grep -Fxq 'verify store' "$work/errors"; then exit 1; fi
grep -Fq 'event-invariant Next' "$work/errors"

sed 's/event:0\.\.2/event:0..1/' "$work/app.cl" > "$work/good.cl"
sed 's/app.cl/good.cl/' "$project" > "$work/good.clproj"
reject event-mismatch modules "$work/good.clproj" --require-events "$work/report"
native "$seed" events "$work/good.clproj" --separate > "$work/report"
grep -Fq '"calls":["store"]' "$work/report"
printf '%s\n' "$work/warm" | native "$seed" build "$work/good.clproj" next \
    --separate --require-events "$work/report" --incremental -o "$work/cold" 2>"$work/counts"
grep -q 'incremental verified=0 proof_hits=2 ' "$work/counts"
grep -q 'native compiled=0 code_hits=2' "$work/counts"
cmp "$work/cold" "$work/warm"
bad_start "$work/warm" 2
printf '1\n1\n0\n' | native "$work/warm" 0 > "$work/out"
printf '1\n1\n0\n' | cmp - "$work/out"
# The same event proof is cached, but the current edges and baselines
# still have to match. Keep the program and every parameter unchanged.
cp "$work/good.clproj" "$project"
begin_round start
sed 's/invariant \[cell\]/invariant []/' "$work/good.clproj" > "$project"
reject_next
grep -Fq 'missing-dependency cell' "$work/errors"
cp "$work/good.clproj" "$project"
cp "$work/report" "$work/lock"
begin_round locked --require-events "$work/lock"
printf '{}\n' > "$work/lock"
reject_next
if grep -q '^verify ' "$work/errors"; then exit 1; fi
grep -Fq 'event-mismatch' "$work/errors"
echo 'AMD64 event invariant checks passed'
