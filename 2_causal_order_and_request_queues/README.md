This is a continuation of `../1_understanding_causal_order_and_tla_hello_world`

I have introduced a queue to the naive system `../1_understanding_causal_order_and_tla_hello_world/Naive.tla`.

In the previous version I used a `history` variable that kept a complete sequence of all events, representing their true order.

This approach proved to not scale with TLC, since the sequence makes every state becomes unique and prevents optimizations from occurring. In this case, it is much more performant to build a set of ordered pairs as we go.

The fix consisted in adding lamport clocks to the process and timestamping each request.

Whenever a new request arrives it is sorted into the queue using the timestamps and, in case of ties, the process IDs.

This model has an issue, we have no way of knowing if the head of the queue can be processed, since there could be a causally related older request still in flight. This will be a good next exploration.