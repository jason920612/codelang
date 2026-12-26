// Start and Finish have no effect outside the expected phase.
intent NextPhase(phase:0..2 @Phase, command:0..2 @Command) -> 0..2 @Phase {
    uses [];
    ensures result==(command==Command.Reset ? Phase.Waiting :
        command==Command.Start ? (phase==Phase.Waiting ? Phase.Running : phase) :
        phase==Phase.Running ? Phase.Finished : phase);
}
match nextPhase implements NextPhase {
    [command]
    Start  { [phase] return phase==Phase.Waiting ? Phase.Running : phase; }
    Finish { [phase] return phase==Phase.Running ? Phase.Finished : phase; }
    Reset  { [] return Phase.Waiting; }
}
