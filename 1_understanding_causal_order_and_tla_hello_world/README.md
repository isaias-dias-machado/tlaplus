This is my first TLA+ specification after reading the first 7 chapters of `Specifying Systems`.

It is about understanding causality in message passing and how to detect miss ordering of messages on receipt.

`Naive.tla` is a system where processes send fire and forget messages through a network that can compromise ordering.

`Shared.tla` contains the type invariant `CausalDeliveryOrderOK` which is used to the detect the failure of system `Naive.tla`.

`NaiveFix.tla` is fix to the naive system with yet another naive system that addresses the invariant failure using stop-and-wait channels between processes.

This was my hello world to TLA+. On the next exploration I will try to use a queue instead of considering arrival order in the hope of boosting system performance by allowing more requests to be concurrent. 
