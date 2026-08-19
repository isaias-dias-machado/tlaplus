---- MODULE Naive ----
EXTENDS TLC, Naturals, Sequences

CONSTANT ProcSet
CONSTANT MaxRequests

(* Set of requests in flight *)
VARIABLE network

(* Sequence of sending and receipt of requests *)
VARIABLE history

VARIABLE request_id_counter

Shared == INSTANCE Shared

Constraint == request_id_counter < MaxRequests

Init ==
  /\ network = {}
  /\ history = <<>>
  /\ request_id_counter = 0

TypeOK ==
  /\ network \subseteq Shared!RequestRecordSet
  /\ Shared!HistoryTypeOK
  /\ request_id_counter \in Nat

----
CausalDeliveryOrderOK == Shared!CausalDeliveryOrderOK
----

Send ==
  \E from \in ProcSet:
    \E to \in ProcSet \ { from }:
      LET Req == [ req_id |-> request_id_counter, from |-> from, to |-> to ]
      IN /\ network' = network \cup { Req }
         /\ history' = Append(history, [ type |-> "send", req |-> Req ])
         /\ request_id_counter' = request_id_counter + 1

Receive ==
  \E req \in network:
    /\ history' = Append(history, [ type |-> "recv", req |-> req ])
    /\ network' = network \ { req }
    /\ UNCHANGED << request_id_counter >>

Next == Send \/ Receive

Spec == Init /\ [][Next]_<< network, history, request_id_counter >>

====
