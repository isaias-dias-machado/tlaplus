---- MODULE Fix ----
EXTENDS TLC, Naturals, Sequences

CONSTANT ProcSet
CONSTANT NoVal
CONSTANT MaxRequests

ASSUME \A p \in ProcSet: p \in Nat

(* Set of requests in flight *)
VARIABLE network

(* A history sequence variable, like the one in
../1_understanding_causal_order_and_tla_hello_world, doesn't scale well in TLC,
since it makes every state distinct. As request creation occurs we will store
causal edges representing request ids. *)
VARIABLE causal_graph
VARIABLE process_local_sent_requests_set
VARIABLE process_local_recv_requests_set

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
  /\ causal_graph = {}
  /\ process_local_sent_requests_set = [p \in ProcSet |-> {}]
  /\ process_local_recv_requests_set = [p \in ProcSet |-> {}]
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
  /\ causal_graph \subseteq ( Nat \X Nat )
  /\ process_local_sent_requests_set \in [ProcSet -> SUBSET Nat]
  /\ process_local_recv_requests_set \in [ProcSet -> SUBSET Nat]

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
            /\ causal_graph' =
                 causal_graph \cup
                     {<< old, request_id_counter >>:
                       old \in process_local_sent_requests_set[from]
                     } \cup
                   {<< old, request_id_counter >>:
                     old \in process_local_recv_requests_set[from]
                   }
            /\ process_local_sent_requests_set' =
                 [process_local_sent_requests_set EXCEPT
                 ![from] =
                 @ \cup { request_id_counter }]
            /\ request_id_counter' = request_id_counter + 1
            /\ clock' = [clock EXCEPT ![from] = @ + 1]
            /\ UNCHANGED << queue, process_local_recv_requests_set >>

Receive ==
  \E req \in network:
    /\ process_local_recv_requests_set' =
         [process_local_recv_requests_set EXCEPT
         ![req.to] =
         @ \cup { req.req_id }]
    /\ network' = network \ { req }
    /\ clock' = [clock EXCEPT ![req.to] = Max(@, req.timestamp) + 1]
    /\ queue' =
         [queue EXCEPT ![req.to] = SortSeq(Append(@, req), CompareClocks)]
    /\ UNCHANGED << causal_graph,
          request_id_counter,
          process_local_sent_requests_set
       >>

Next == Send \/ Receive

Spec ==
  Init /\
    [][Next]_<< network,
       process_local_sent_requests_set,
       process_local_recv_requests_set,
       clock,
       queue,
       request_id_counter,
       causal_graph
    >>

====
