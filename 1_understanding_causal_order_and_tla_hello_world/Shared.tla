---- MODULE Shared ----
EXTENDS TLC, Sequences, Naturals

CONSTANT ProcSet
VARIABLE history

RequestRecordSet == [req_id:Nat, from:ProcSet, to:ProcSet ]
HistoryTypeOK ==
  history \in Seq([type:{ "send", "recv" }, req:RequestRecordSet ])

(*========================= CAUSAL ORDER INVARIANT ===========================*)
(* violating history :: 
    System view:
        1 :> type |-> "send", req |-> [req_id |-> 0, from |-> A, to |-> C]

        2 :> type |-> "send", req |-> [req_id |-> 1, from |-> A, to |-> B]
        3 :> type |-> "recv", req |-> [req_id |-> 1, from |-> A, to |-> B]

        4 :> type |-> "send", req |-> [req_id |-> 2, from |-> B, to |-> C]
        5 :> type |-> "recv", req |-> [req_id |-> 2, from |-> B, to |-> C]

        6 :> type |-> "recv", req |-> [req_id |-> 0, from |-> A, to |-> C]

    Process C view:
        5 :> type |-> "recv", req |-> [req_id |-> 2, from |-> B, to |-> C]
        6 :> type |-> "recv", req |-> [req_id |-> 0, from |-> A, to |-> C]
    
    Assuming CausalDeliveryOrderOK, then process C ordering of requests is not
    allowed.  Lets trace the Relation to prove it is invalid.

    1. Since req_id both originates from process A, forming the pair {<<0,1>>}.
    2. The receipt of request 1 and sending of request 2 extends the relation
    {<<0,1>>, <<1, 2>>}.
    3. 2 arrives first at C, when 0 is received then the relation is extended
    one more time {<<0,1>>, <<1,2>>, <<2,0>>}.

    Remember rule 3: (3) If a -> b and b -> c then a -> c. Two distinct events a
    and b are said to be concurrent if a -/-> b and b -/-> a.

    We can apply it to our relation:
        1. <<0,1>> and <<1,2>> implies <<0,2>>
        2. <<0, 2>> and <<2, 0>> implies <<0, 0>>
    
    Since the relation becomes not irreflexive, which in this case means that
    causal delivery order at the scheduler was violated
*)
ProcessViewIndices(p) ==
  {<<i ,j>> \in ( DOMAIN history ) \X ( DOMAIN history ):
    /\ history[i].req.to = p
    /\ history[j].req.to = p
    /\ history[i].type = "recv"
    /\ history[j].type = "recv"
    /\ i < j
  }

ProcessViewRelation(p) ==
  {<< history[q[1]].req.req_id, history[q[2]].req.req_id >>:
    q \in ProcessViewIndices(p)
  }

(* SameProcessRelation example: 
    1 :> type |-> "send", req |-> [req_id |-> 0, from |-> A, to |-> C]
    2 :> type |-> "send", req |-> [req_id |-> 1, from |-> A, to |-> B]
    3 :> type |-> "send", req |-> [req_id |-> 2, from |-> B, to |-> C]
    4 :> type |-> "send", req |-> [req_id |-> 3, from |-> B, to |-> A]
    originates the relation: {<<0, 1>>, <<2, 3>>}; which uses request IDs.
 *)
SameProcessIndices ==
  {<<i ,j>> \in ( DOMAIN history ) \X ( DOMAIN history ):
    /\ history[i].req.from = history[j].req.from
    /\ history[i].type = "send"
    /\ history[j].type = "send"
    /\ i < j
  }

SameProcessRelation ==
  {<< history[p[1]].req.req_id, history[p[2]].req.req_id >>:
    p \in SameProcessIndices
  }

(* RecvSendRelation example: 
    3 :> type |-> "recv", req |-> [req_id |-> 1, from |-> A, to |-> B]
    4 :> type |-> "send", req |-> [req_id |-> 2, from |-> B, to |-> C]

    originates the relation: {<<1, 2>>}.
 *)
RecvSendIndices ==
  {<<i ,j>> \in ( DOMAIN history ) \X ( DOMAIN history ):
    /\ history[i].req.to = history[j].req.from
    /\ history[i].type = "recv"
    /\ history[j].type = "send"
    /\ i < j
  }

RecvSendRelation ==
  {<< history[p[1]].req.req_id, history[p[2]].req.req_id >>:
    p \in RecvSendIndices
  }

AllRequests(R) == {r[1]: r \in R} \cup {r[2]: r \in R}

(* TransitiveClosure explanation on github: tlaplus/Examples -> TransitiveClosure.tla*)
TC(R) ==
  LET S == AllRequests(R)
      RECURSIVE TCR(_)
      TCR(T) ==
        IF T = {}
        THEN R
        ELSE LET r == CHOOSE s \in T: TRUE
                 RR == TCR(T \ { r })
          IN RR \cup
                {<<s ,t>> \in S \X S: << s, r >> \in RR /\ << r, t >> \in RR}
  IN TCR(S)

Relation(p) ==
  TC(SameProcessRelation \cup RecvSendRelation \cup ProcessViewRelation(p))

CausalDeliveryOrderOK ==
  \A p \in ProcSet:
    \A x \in AllRequests(Relation(p)): << x, x >> \notin Relation(p)
----

====