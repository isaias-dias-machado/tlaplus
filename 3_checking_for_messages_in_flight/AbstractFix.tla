---- MODULE AbstractFix ----
EXTENDS TLC, Naturals, Sequences

CONSTANT ProcSet
CONSTANT NoVal
CONSTANT MaxTimestamp

ASSUME \A p \in ProcSet: p \in Nat

(* network  - Set of requests in flight *)
(* queue    -  Each process has a queue that stores requests as they arrive *)
(* clock    - Each process has a clock that which it uses to timestamp requests *)
VARIABLE network, queue, clock
vars == << network, queue, clock >>

Shared == INSTANCE Shared

Constraint == clock <= MaxTimestamp

Init ==
  /\ network = {}
  /\ queue = [p \in ProcSet |-> <<>>]
  /\ clock = [p \in ProcSet |-> 0]

RequestRecordSet == [from:ProcSet, to:ProcSet, timestamp:Nat ]

TypeOK ==
  /\ network \subseteq RequestRecordSet
  \*   /\ history \in Seq([type:{ "send", "recv" }, req:RequestRecordSet ])
  /\ queue \in [ProcSet -> Seq(RequestRecordSet)]
  /\ clock \in [ProcSet -> Nat]


Send ==
  /\ \E from \in ProcSet:
       \E to \in ProcSet \ { from }:
         LET Req == [ from |-> from, to |-> to, timestamp |-> clock[from] ]
         IN /\ network' = network \cup { Req }
            /\ clock' = [clock EXCEPT ![from] = @ + 1]
            /\ UNCHANGED << queue >>

Receive ==
  \E req \in network:
    /\ network' = network \ { req }
    /\ clock' = [clock EXCEPT ![req.to] = Shared!Max(@, req.timestamp) + 1]
    /\ queue' =
         [queue EXCEPT
         ![req.to] =
         SortSeq(Append(@, req), Shared!IsFirstTimestampLessThanSecond)]

SafePop ==
  \E p \in ProcSet:
    /\ queue[p] # <<>>
    /\ \A req \in network: \* enabled if there is no earlier request in flight
         Shared!IsFirstTimestampLessThanSecond(Head(queue[p]), req)
    /\ queue' = [queue EXCEPT ![p] = Tail(@)]
    /\ UNCHANGED << network, clock >>

Next == Send \/ Receive \/ SafePop

Spec == Init /\ [][Next]_vars

====