---- MODULE Fix ----
EXTENDS TLC, Naturals, Sequences

CONSTANT ProcSet
CONSTANT NoVal
CONSTANT MaxRequests

ASSUME \A p \in ProcSet: p \in Nat

(* The following four variables are not part of the protocol, they are used to
generate state that can be checked by CausalOrderOK *)
VARIABLE causal_graph_request_made
VARIABLE process_local_causal_graph_request_popped
VARIABLE process_local_last_event_request_id
VARIABLE process_local_last_popped


(* Set of requests in flight *)
VARIABLE network

(* Each process has a queue that stores requests as they arrive *)
VARIABLE queue

(* Each process has a clock that which it uses to timestamp requests *)
VARIABLE clock

(* Used in conjunction with history to validate the order in which requests are made *)
VARIABLE request_id_counter


Shared == INSTANCE Shared

Constraint == request_id_counter <= MaxRequests

Init ==
  /\ network = {}
  \*   /\ history = <<>>
  /\ causal_graph_request_made = {}
  /\ process_local_causal_graph_request_popped = [p \in ProcSet |-> {}]
  /\ process_local_last_event_request_id = [p \in ProcSet |-> NoVal]
  /\ process_local_last_popped = [p \in ProcSet |-> NoVal]
  /\ request_id_counter = 1
  /\ queue = [p \in ProcSet |-> <<>>]
  /\ clock = [p \in ProcSet |-> 0]

RequestRecordSet == [req_id:Nat, from:ProcSet, to:ProcSet, timestamp:Nat ]

TypeOK ==
  /\ network \subseteq RequestRecordSet
  \*   /\ history \in Seq([type:{ "send", "recv" }, req:RequestRecordSet ])
  /\ queue \in [ProcSet -> Seq(RequestRecordSet)]
  /\ clock \in [ProcSet -> Nat]
  /\ request_id_counter \in Nat
  /\ causal_graph_request_made \subseteq ( Nat \X Nat )
  /\ process_local_last_event_request_id \in [ProcSet -> Nat \cup { NoVal }]
  /\ process_local_causal_graph_request_popped \in
       [ProcSet -> SUBSET ( Nat \X Nat )]
  /\ process_local_last_popped \in [ProcSet -> Nat \cup { NoVal }]

----
CausalOrderOK ==
  \A p \in ProcSet:
    \A x \in Shared!AllRequests(causal_graph_request_made):
      << x, x >> \notin
        Shared!TC(causal_graph_request_made \cup
            process_local_causal_graph_request_popped[p])
----
CompareClocks(req1, req2) ==
  \/ req1.timestamp < req2.timestamp
  \/ req1.timestamp = req2.timestamp /\ req1.from < req2.from

Max(a, b) == IF a > b THEN a ELSE b
----

Send ==
  /\ \E from \in ProcSet:
       \E to \in ProcSet \ { from }:
         LET Req ==
               [ req_id |-> request_id_counter,
                 from |-> from,
                 to |-> to,
                 timestamp |-> clock[from]
               ]
         IN /\ network' = network \cup { Req }
            /\ causal_graph_request_made' =
                 IF process_local_last_event_request_id[from] = NoVal
                 THEN causal_graph_request_made
                 ELSE causal_graph_request_made \cup
                     { << process_local_last_event_request_id[from],
                          request_id_counter
                       >>
                     }
            /\ process_local_last_event_request_id' =
                 [process_local_last_event_request_id EXCEPT
                 ![from] =
                 request_id_counter]
            /\ request_id_counter' = request_id_counter + 1
            /\ clock' = [clock EXCEPT ![from] = @ + 1]
            /\ UNCHANGED << queue,
                  process_local_causal_graph_request_popped,
                  process_local_last_popped
               >>

Receive ==
  \E req \in network:
    /\ process_local_last_event_request_id' =
         [process_local_last_event_request_id EXCEPT ![req.to] = req.req_id]
    /\ network' = network \ { req }
    /\ clock' = [clock EXCEPT ![req.to] = Max(@, req.timestamp) + 1]
    /\ queue' =
         [queue EXCEPT ![req.to] = SortSeq(Append(@, req), CompareClocks)]
    /\ UNCHANGED << causal_graph_request_made,
          request_id_counter,
          process_local_causal_graph_request_popped,
          process_local_last_popped
       >>

SafePop ==
  \E p \in ProcSet:
    /\ queue[p] # <<>>
    /\ \A req \in network: req.to = p => CompareClocks(Head(queue[p]), req)
    \* enabled if there is no earlier request in flight
    /\ queue' = [queue EXCEPT ![p] = Tail(@)]
    /\ process_local_last_popped' =
         [process_local_last_popped EXCEPT ![p] = Head(queue[p]).req_id]
    /\ process_local_causal_graph_request_popped' =
         IF process_local_last_popped[p] = NoVal
         THEN process_local_causal_graph_request_popped
         ELSE [process_local_causal_graph_request_popped EXCEPT
           ![p] =
           @ \cup
             { << process_local_last_popped[p], process_local_last_popped'[p] >>
             }]
    /\ UNCHANGED << causal_graph_request_made,
          network,
          process_local_last_event_request_id,
          request_id_counter,
          clock
       >>

Next == Send \/ Receive \/ SafePop

Spec ==
  Init /\
    [][Next]_<< network,
       process_local_causal_graph_request_popped,
       process_local_last_popped,
       process_local_last_event_request_id,
       clock,
       queue,
       request_id_counter,
       causal_graph_request_made
    >>

====
