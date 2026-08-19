---- MODULE Naive ----
EXTENDS TLC, Naturals, Sequences

CONSTANT ProcSet
CONSTANT MaxRequests
CONSTANT NoVal

(* Set of requests in flight *)
VARIABLE network

(* A history sequence variable, like the one in
../1_understanding_causal_order_and_tla_hello_world, doesn't scale well in TLC,
since it makes every state distinct. As request creation occurs we will store
causal edges representing request ids. *)
VARIABLE causal_graph
VARIABLE process_local_last_event_request_id

(* Each process has a queue that stores requests as they arrive *)
VARIABLE queue

VARIABLE request_id_counter

Shared == INSTANCE Shared

Constraint == request_id_counter < MaxRequests

Init ==
  /\ network = {}
  /\ causal_graph = {}
  /\ process_local_last_event_request_id = [p \in ProcSet |-> NoVal]
  /\ request_id_counter = 0
  /\ queue = [p \in ProcSet |-> <<>>]

RequestRecordSet == [req_id:Nat, from:ProcSet, to:ProcSet ]

TypeOK ==
  /\ network \subseteq RequestRecordSet
  /\ queue \in [ProcSet -> Seq(RequestRecordSet)]
  /\ request_id_counter \in Nat
  /\ causal_graph \subseteq ( Nat \X Nat )
  /\ process_local_last_event_request_id \in [ProcSet -> Nat \cup { NoVal }]

----
BuildCausalOrderQueue(p) ==
  LET Unmapped ==
        {<<i ,j>> \in ( DOMAIN queue[p] ) \X ( DOMAIN queue[p] ): i < j}
  IN {<< queue[p][q[1]].req_id, queue[p][q[2]].req_id >>:
        q \in Unmapped
      }


CausalOrderOK ==
  \A p \in ProcSet:
    \A x \in Shared!AllRequests(causal_graph):
      << x, x >> \notin Shared!TC(causal_graph \cup BuildCausalOrderQueue(p))
----

Send ==
  \E from \in ProcSet:
    \E to \in ProcSet \ { from }:
      LET Req == [ req_id |-> request_id_counter, from |-> from, to |-> to ]
      IN /\ network' = network \cup { Req }
         /\ causal_graph' =
              IF process_local_last_event_request_id[from] = NoVal
              THEN causal_graph
              ELSE causal_graph \cup
                  { << process_local_last_event_request_id[from],
                       request_id_counter
                    >>
                  }
         /\ process_local_last_event_request_id' =
              [process_local_last_event_request_id EXCEPT
              ![Req.to] =
              Req.req_id]
         /\ request_id_counter' = request_id_counter + 1
         /\ UNCHANGED << queue >>

Receive ==
  \E req \in network:
    /\ process_local_last_event_request_id' =
         [process_local_last_event_request_id EXCEPT ![req.to] = req.req_id]
    /\ network' = network \ { req }
    /\ queue' = [queue EXCEPT ![req.to] = Append(@, req)]
    /\ UNCHANGED << causal_graph, request_id_counter >>

Next == Send \/ Receive

Spec ==
  Init /\
    [][Next]_<< network,
       causal_graph,
       process_local_last_event_request_id,
       request_id_counter
    >>

====
