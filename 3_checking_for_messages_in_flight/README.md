On `./2_causal_order_and_request_queues` I created a system where processes talk to each other, each storing the requests that they receive in an order that respects causal order.

But just storing in a queue is a bit unhelpful. We need to do something with the messages in the queue, whether it is logging them to disk or perform some action.

This creates the following problem: if the head of the queue is consumed while a (causally related) earlier request is still in flight, then we are still getting causality inconsistencies. `Naive.tla` represents this system.

Lets say we have 4 processes: A, B, C, D

C receives a message from A, but an earlier message from B is still in flight. The only one who knows about this message can only be B, but C doesn't know that.

`Fix.tla` contains an abstract specification that uses global state to determine if the `Pop` action is enabled. We will actually rename `Pop` to `SafePop`. This module will serve as a refinement mapping for the protocol that will live in FixProtocol.tla

---

This means that C has to ask/challenge all the processes in the group (except A) if they have have sent an earlier message than the one just received.

This raises the question, should processes send this broadcast Challenge every time they receive a message, or every time they want to pop from the queue?

Challenging every time a message arrives seems the simpler model, while it feels like Challenging on queue pop might be better for optimization opportunities.

To fix this we will consider that each process remembers the messages that they sent until the receiving process challenges them.

The receiving process also has to communicate/confirm each time it decides to add a request to the queue, so that other processes can forget about requests that are dealt with. This also creates the opportunity to replicate the receive queue if we want to have a global replicated queue.