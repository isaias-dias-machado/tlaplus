---- MODULE NaiveFix ----
EXTENDS TLC, Sequences, Naturals

VARIABLE chn, history, request_id_counter
vars == << chn, history, request_id_counter >>
CONSTANT ProcSet, NoVal, MaxRequests

Shared == INSTANCE Shared

Constraint == request_id_counter < MaxRequests

RequestRecordSet == [req_id:0 .. MaxRequests, from:ProcSet, to:ProcSet ]
Request(id, from_pid, to_pid) ==
  [ req_id |-> id, from |-> from_pid, to |-> to_pid ]

EventRecordSet == [type:{ "send", "recv" }, req:RequestRecordSet ]
Event(type, req) == [ type |-> type, req |-> req ]

Init ==
  /\ history = <<>>
  /\ request_id_counter = 0
  /\ chn =
       [from \in ProcSet |->
         [to \in ( ProcSet \ { from } ) |->
           [ req |-> NoVal, rdy |-> 0, ack |-> 0 ]
         ]
       ]

TypeOK ==
  /\ \A p \in ProcSet:
       \A p1 \in ProcSet \ { p }:
         /\ chn[p][p1].ack \in { 0, 1 }
         /\ chn[p][p1].rdy \in { 0, 1 }
         /\ chn[p][p1].req \in ( Shared!RequestRecordSet \cup { NoVal } )
  /\ Shared!HistoryTypeOK
  /\ request_id_counter \in 0 .. MaxRequests

----

Send(p) ==
  /\ \A to \in ProcSet \ { p }: chn[p][to].ack = chn[p][to].rdy
  /\ \E to \in ProcSet \ { p }:
       \* pid 0 corresponds to the scheduler which doesn't send requests
       /\ LET req == Request(request_id_counter, p, to)
          IN /\ chn' =
                  [chn EXCEPT
                  ![p] =
                  [@ EXCEPT
                  ![to] =
                  [ req |-> req, ack |-> @.ack, rdy |-> 1 - @.rdy ]]]
             /\ history' = Append(history, Event("send", req))
             /\ request_id_counter' = request_id_counter + 1

\* REVIEW[modeling]: If `Constraint` is not selected in the TLC model, `Send` remains enabled at `MaxRequests` and produces a counter and subsequent request outside the ranges admitted by `TypeOK` and `RequestRecordSet`. The bound is configuration-dependent rather than part of the transition relation.
Receive(p) ==
  /\ \E from \in ProcSet \ { p }:
       /\ chn[from][p].rdy # chn[from][p].ack
       /\ LET req == chn[from][p].req
          IN /\ chn' =
                  [chn EXCEPT
                  ![from] =
                  [@ EXCEPT
                  ![p] =
                  [ req |-> req, ack |-> 1 - @.ack, rdy |-> @.rdy ]]]
             /\ history' = Append(history, Event("recv", req))
       /\ UNCHANGED << request_id_counter >>

Next ==
  \/ \E p \in ProcSet: Send(p)
  \/ \E p \in ProcSet: Receive(p)

Spec == Init /\ [][Next]_vars
====
