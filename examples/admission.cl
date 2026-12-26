// Count only complete "enter" requests that fit. Report the final
// count on clean EOF. A partial line cannot admit another person.
intent Admit(state:GateState, input:Request) -> -1..1000000 {
    uses [];
    requires state.count[0]<=state.capacity;
    updates state.count[0] = input.status==InputStatus.Line && input.line=="enter" &&
        state.count[0]<state.capacity ? state.count[0]+1 : state.count[0];
    ensures result==(input.status==InputStatus.Line ?
        (input.line=="enter" && state.count[0]<state.capacity ? state.count[0]+1 : state.count[0]) :
        input.status==InputStatus.End ? state.count[0] : -1);
}
proc admit implements Admit {
    [state.count] var count = state.count[0];
    [input.status,input.line,count,state.capacity] if (input.status==InputStatus.Line &&
            input.line=="enter" && count<state.capacity) {
        [count] count = count+1;
    }
    [state.count,count] state.count[0] = count;
    [input.status,count] return input.status==InputStatus.Line || input.status==InputStatus.End ? count : -1;
}
