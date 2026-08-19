---- MODULE Shared ----
EXTENDS TLC, Sequences, Naturals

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
====