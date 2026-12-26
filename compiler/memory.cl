// Frame starts are multiples of 64 scalar slots. Each of 1024 activations
// owns 1024 array cells. A final 1024-cell region holds entry arguments.
buffer flowMemory[1048576];
buffer entryMemory[1024];
