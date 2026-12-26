// Return the old primary phase, update that lane and leave the backup alone.
intent Dispatch(board[2 @Lane]:0..2 @Phase, command:0..2 @Command) -> 0..2 @Phase {
    uses [NextPhase];
    updates board[Lane.Primary] = command==Command.Reset ? Phase.Waiting :
        command==Command.Start ? (board[Lane.Primary]==Phase.Waiting ? Phase.Running : board[Lane.Primary]) :
        board[Lane.Primary]==Phase.Running ? Phase.Finished : board[Lane.Primary];
    ensures result==board[Lane.Primary];
}
proc dispatch implements Dispatch {
    [board] var previous:0..2 @Phase = board[Lane.Primary];
    [nextPhase,previous,command] var next:0..2 @Phase = nextPhase(previous,command);
    [board,next] board[Lane.Primary] = next;
    [previous] return previous;
}
