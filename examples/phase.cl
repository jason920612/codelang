// Each step advances one phase. The final state is stable.
intent Advance(phase:0..2 @Phase) -> 0..2 @Phase {
    uses [];
    ensures result==(phase<2 ? phase+1 : phase);
}
match advance implements Advance {
    [phase]
    Phase.Waiting  { [phase] return phase+1; }
    Phase.Running  { [phase] return phase+1; }
    Phase.Finished { [phase] return phase; }
}
