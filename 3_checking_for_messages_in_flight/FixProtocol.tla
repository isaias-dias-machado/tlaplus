---- MODULE FixProtocol ----
EXTENDS TLC, Naturals, Sequences

CONSTANT ProcSet
CONSTANT NoVal
CONSTANT MaxRequests

ASSUME \A p \in ProcSet: p \in Nat

(* The following six variables are not part of the protocol, they are used to
generate state that can be checked by CausalOrderOK *)
VARIABLE causal_graph
VARIABLE process_local_sent_requests_set
VARIABLE process_local_recv_requests_set
VARIABLE process_local_causal_graph_request_popped
VARIABLE process_local_last_popped
VARIABLE request_id_counter
(* TLC performance. Prevent Asks before a new message arrives at the process *)
VARIABLE has_queue_changed

(* Set of requests in flight *)
VARIABLE network

(* Each process has a queue that stores requests as they arrive *)
VARIABLE queue
(* Each process contains a set of sent requests *)
VARIABLE sent

(*The question being asked is: Do you believe this request is the earliest you remember*)
(* Tracks the state of the ask protocol
A process can ask if their queue is not empty and if ask_state is "ready".
If a process is in a middle of a ask this variable is set to "busy".
If a process answers with "no", the state flips to "ready".
If a request is successfully popped the state flips to "ready"*)
VARIABLE ask_state

(* Tracks the processes that haven't replied to an ask *)
VARIABLE ask_pending

(* Each process and ask/answer message holds a reference to the ongoing ask, so
that messages from unrelated asks can influence different ask rounds *)
VARIABLE ask_reference

(* Each process has a clock that which it uses to timestamp requests *)
VARIABLE clock

vars ==
  << ask_state,
     ask_pending,
     ask_reference,
     network,
     sent,
     queue,
     clock,
     has_queue_changed,
     causal_graph,
     process_local_sent_requests_set,
     process_local_recv_requests_set,
     process_local_causal_graph_request_popped,
     process_local_last_popped,
     request_id_counter
  >>


Shared == INSTANCE Shared

Constraint == request_id_counter <= MaxRequests

Init ==
  /\ network = {}
  /\ queue = [p \in ProcSet |-> <<>>]
  /\ sent = [p \in ProcSet |-> {}]
  /\ clock = [p \in ProcSet |-> 0]
  /\ ask_state = [p \in ProcSet |-> "ready"]
  /\ ask_reference = [p \in ProcSet |-> 0]
  /\ ask_pending = [p \in ProcSet |-> {}]
  /\ has_queue_changed = [p \in ProcSet |-> 0]
  /\ causal_graph = {}
  /\ process_local_sent_requests_set = [p \in ProcSet |-> {}]
  /\ process_local_recv_requests_set = [p \in ProcSet |-> {}]
  /\ process_local_causal_graph_request_popped = [p \in ProcSet |-> {}]
  /\ process_local_last_popped = [p \in ProcSet |-> NoVal]
  /\ request_id_counter = 1

RequestRecordSet ==
  [type:{ "req" },
    req_id:Nat,
    from:ProcSet,
    to:ProcSet,
    timestamp:Nat
  ]

AskRecordSet ==
  [type:{ "ask" },
    from:ProcSet,
    to:ProcSet,
    timestamp:Nat,
    ask_reference:Nat,
    req:RequestRecordSet
  ]

AnswerRecordSet ==
  [type:{ "answer" },
    from:ProcSet,
    to:ProcSet,
    timestamp:Nat,
    ask_reference:Nat,
    answer:{ "yes", "no" }
  ]
QueuePopMsgRecordSet ==
  [type:{ "queue_pop" },
    from:ProcSet,
    to:ProcSet,
    timestamp:Nat,
    req:RequestRecordSet
  ]

TypeOK ==
  /\ network \subseteq
       ( RequestRecordSet \cup AskRecordSet \cup AnswerRecordSet \cup
           QueuePopMsgRecordSet
       )
  /\ sent \in [ProcSet -> SUBSET RequestRecordSet]
  /\ queue \in [ProcSet -> Seq(RequestRecordSet)]
  /\ clock \in [ProcSet -> Nat]
  /\ ask_state \in [ProcSet -> { "ready", "busy" }]
  /\ ask_pending \in [ProcSet -> SUBSET ProcSet]
  /\ ask_reference \in [ProcSet -> Nat]
  /\ has_queue_changed \in [ProcSet -> { 0, 1 }]
  /\ causal_graph \subseteq ( Nat \X Nat )
  /\ request_id_counter \in Nat
  /\ process_local_sent_requests_set \in [ProcSet -> SUBSET Nat]
  /\ process_local_recv_requests_set \in [ProcSet -> SUBSET Nat]
  /\ process_local_causal_graph_request_popped \in
       [ProcSet -> SUBSET ( Nat \X Nat )]
  /\ process_local_last_popped \in [ProcSet -> Nat \cup { NoVal }]

----
IsFirstTimestampLessThanSecond(req1, req2) ==
  \/ req1.timestamp < req2.timestamp
  \/ req1.timestamp = req2.timestamp /\ req1.from < req2.from

Max(a, b) == IF a > b THEN a ELSE b
----
CausalOrderOK ==
  \A p \in ProcSet:
    \A x \in Shared!AllRequests(causal_graph):
      << x, x >> \notin
        Shared!TC(causal_graph \cup
            process_local_causal_graph_request_popped[p])

PopOK ==
  \A p \in ProcSet:
    /\ ask_state[p] = "busy"
    /\ ask_pending[p] = {}
    => \A req \in ( network \cap RequestRecordSet ):
      /\ queue[p] # <<>>
      /\ IsFirstTimestampLessThanSecond(Head(queue[p]), req)

----

Send ==
  /\ request_id_counter < MaxRequests
  /\ \E from \in ProcSet:
       \E to \in ProcSet \ { from }:
         LET Req ==
               [ type |-> "req",
                 req_id |-> request_id_counter,
                 from |-> from,
                 to |-> to,
                 timestamp |-> clock[from]
               ]
         IN /\ network' = network \cup { Req }
            /\ sent' = [sent EXCEPT ![from] = @ \cup { Req }]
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
            /\ UNCHANGED << queue,
                  ask_reference,
                  has_queue_changed,
                  process_local_recv_requests_set,
                  process_local_causal_graph_request_popped,
                  process_local_last_popped,
                  ask_state,
                  ask_pending,
                  ask_reference
               >>

ReceiveRequest ==
  \E req \in ( network \cap RequestRecordSet ):
    /\ process_local_recv_requests_set' =
         [process_local_recv_requests_set EXCEPT
         ![req.to] =
         @ \cup { req.req_id }]
    /\ network' = network \ { req }
    /\ clock' = [clock EXCEPT ![req.to] = Max(@, req.timestamp) + 1]
    /\ queue' =
         [queue EXCEPT ![req.to] = SortSeq(Append(@, req), IsFirstTimestampLessThanSecond)]
    /\ has_queue_changed' = [has_queue_changed EXCEPT ![req.to] = 1]
    /\ UNCHANGED << causal_graph,
          ask_reference,
          request_id_counter,
          process_local_sent_requests_set,
          process_local_causal_graph_request_popped,
          process_local_last_popped,
          ask_pending,
          ask_state,
          sent
       >>

Ask ==
  \E p \in ProcSet:
    /\ queue[p] # <<>>
    /\ ask_state[p] = "ready"
    /\ has_queue_changed[p] = 1
    /\ \A req \in sent[p]: IsFirstTimestampLessThanSecond(Head(queue[p]), req)
    \* The head of the queue must be earlier than any sent requests by the process
    /\ has_queue_changed' = [has_queue_changed EXCEPT ![p] = 0]
    /\ network' =
         network \cup
           {[ type |-> "ask",
               from |-> p,
               to |-> q,
               timestamp |-> clock[p],
               ask_reference |-> ask_reference[p] + 1,
               req |-> Head(queue[p])
             ]:
             q \in ProcSet \ { p }
           }
    /\ ask_state' = [ask_state EXCEPT ![p] = "busy"]
    /\ ask_pending' = [ask_pending EXCEPT ![p] = ProcSet \ { p }]
    /\ ask_reference' = [ask_reference EXCEPT ![p] = ask_reference[p] + 1]
    /\ clock' = [clock EXCEPT ![p] = @ + 1]
    /\ UNCHANGED << queue,
          process_local_sent_requests_set,
          process_local_recv_requests_set,
          process_local_causal_graph_request_popped,
          process_local_last_popped,
          request_id_counter,
          causal_graph,
          sent
       >>

ReceiveAsk ==
  LET Answer(ask, t, a) ==
        [ type |-> "answer",
          from |-> ask.to,
          to |-> ask.from,
          timestamp |-> t,
          ask_reference |-> ask.ask_reference,
          answer |-> a
        ]
  IN \E ask \in ( network \cap AskRecordSet ):
        /\ network' =
             ( network \ { ask } ) \cup
               { Answer(ask, Max(clock[ask.to], ask.timestamp), IF \E req \in sent[ask.to]:
                       IsFirstTimestampLessThanSecond(req, ask.req)
                   THEN "no"
                   ELSE "yes")
               }
        /\ sent' =
             IF ask.req \in sent[ask.to]
             THEN [sent EXCEPT ![ask.to] = @ \ { ask.req }]
             ELSE sent
        /\ clock' = [clock EXCEPT ![ask.to] = Max(@, ask.timestamp) + 1]
        /\ UNCHANGED << causal_graph,
              ask_reference,
              has_queue_changed,
              process_local_sent_requests_set,
              process_local_recv_requests_set,
              process_local_causal_graph_request_popped,
              process_local_last_popped,
              queue,
              request_id_counter,
              ask_pending,
              ask_state
           >>

ReceiveAnswerDiscard ==
  \E answer \in ( network \cap AnswerRecordSet ):
    /\ \/ ask_state[answer.to] = "ready"
       \/ ask_reference[answer.to] # answer.ask_reference
    /\ network' = network \ { answer }
    /\ UNCHANGED << queue,
          ask_pending,
          ask_state,
          clock,
          ask_reference,
          sent,
          has_queue_changed,
          causal_graph,
          process_local_sent_requests_set,
          process_local_recv_requests_set,
          process_local_causal_graph_request_popped,
          process_local_last_popped,
          request_id_counter
       >>


ReceiveAnswerNo ==
  \E answer \in ( network \cap AnswerRecordSet ):
    /\ ask_reference[answer.to] = answer.ask_reference
    /\ ask_state[answer.to] = "busy"
    /\ answer.answer = "no"
    /\ ask_state' = [ask_state EXCEPT ![answer.to] = "ready"]
    /\ network' = network \ { answer }
    /\ clock' = [clock EXCEPT ![answer.to] = Max(@, answer.timestamp) + 1]
    /\ UNCHANGED << causal_graph,
          ask_reference,
          has_queue_changed,
          process_local_sent_requests_set,
          process_local_recv_requests_set,
          process_local_causal_graph_request_popped,
          process_local_last_popped,
          request_id_counter,
          sent,
          queue,
          ask_pending
       >>

ReceiveAnswerYes ==
  \E answer \in ( network \cap AnswerRecordSet ):
    /\ ask_reference[answer.to] = answer.ask_reference
    /\ ask_state[answer.to] = "busy"
    /\ answer.answer = "yes"
    /\ ask_pending' = [ask_pending EXCEPT ![answer.to] = @ \ { answer.from }]
    /\ network' = network \ { answer }
    /\ clock' = [clock EXCEPT ![answer.to] = Max(@, answer.timestamp) + 1]
    /\ UNCHANGED << causal_graph,
          ask_reference,
          has_queue_changed,
          process_local_sent_requests_set,
          process_local_recv_requests_set,
          process_local_causal_graph_request_popped,
          process_local_last_popped,
          request_id_counter,
          sent,
          ask_state,
          queue
       >>

Pop ==
  \E p \in ProcSet:
    /\ ask_state[p] = "busy"
    /\ ask_pending[p] = {}
    /\ ask_state' = [ask_state EXCEPT ![p] = "ready"]
    /\ queue' = [queue EXCEPT ![p] = Tail(@)]
    /\ has_queue_changed' = [has_queue_changed EXCEPT ![p] = 1]
    /\ network' =
         network \cup
           {[ type |-> "queue_pop",
               from |-> p,
               to |-> q,
               timestamp |-> clock[p],
               req |-> Head(queue[p])
             ]:
             q \in ProcSet \ { p }
           }
    /\ clock' = [clock EXCEPT ![p] = @ + 1]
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
    /\ UNCHANGED << causal_graph,
          ask_reference,
          process_local_sent_requests_set,
          process_local_recv_requests_set,
          request_id_counter,
          sent,
          ask_pending
       >>

ReceiveQueuePop ==
  \E pop_msg \in ( network \cap QueuePopMsgRecordSet ):
    /\ has_queue_changed' = [has_queue_changed EXCEPT ![pop_msg.to] = 1]
    /\ network' = network \ { pop_msg }
    /\ clock' =
         [clock EXCEPT
         ![pop_msg.to] =
         Max(pop_msg.timestamp, clock[pop_msg.to]) + 1]
    /\ UNCHANGED << causal_graph,
          ask_state,
          process_local_sent_requests_set,
          process_local_recv_requests_set,
          process_local_causal_graph_request_popped,
          process_local_last_popped,
          queue,
          ask_reference,
          request_id_counter,
          sent,
          ask_pending
       >>

Next ==
  \/ Send
  \/ ReceiveRequest
  \/ Ask
  \/ ReceiveAsk
  \/ ReceiveAnswerYes
  \/ ReceiveAnswerNo
  \/ ReceiveAnswerDiscard
  \/ ReceiveQueuePop
  \/ Pop

Spec == Init /\ [][Next]_vars
====
