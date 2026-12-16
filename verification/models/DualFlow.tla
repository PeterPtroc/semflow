------------------------------- MODULE DualFlow -------------------------------
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS K, PA, PB, CA, CB, Plan

Kinds == {"A", "B"}
Producers == PA \cup PB
Consumers == CA \cup CB
Children == Producers \cup Consumers
Kind(a) == IF a \in PA \cup CA THEN "A" ELSE "B"
ProducersOf(t) == {p \in Producers : Kind(p) = t}
ConsumersOf(t) == {c \in Consumers : Kind(c) = t}
Acts == {PA, PB, CA, CB}
None == "none"
Parent == "parent"
Range(f) == {f[i] : i \in DOMAIN f}
Tasks == UNION {Range(Plan[p]) : p \in Producers}
TaskKind(id) == IF id \in UNION {Range(Plan[p]) : p \in PA} THEN "A" ELSE "B"

ASSUME /\ K \in Nat /\ K >= 2
       /\ \A group \in Acts : group # {} /\ group \subseteq STRING
       /\ \A group \in Acts : \A a \in group :
             Cardinality({g \in Acts : a \in g}) = 1
       /\ Cardinality(Acts) = 4
       /\ {None, Parent} \intersect Children = {}
       /\ DOMAIN Plan = Producers /\ Tasks \subseteq (Nat \ {0})
       /\ \A id \in Tasks :
             Cardinality({<<p, j>> \in UNION { {p} \X DOMAIN Plan[p] :
                          p \in Producers } : Plan[p][j] = id}) = 1

\* Scenario definitions are substituted for Plan by the TLC configurations.
PlanMixed == [p \in Producers |-> IF p \in PA THEN <<7, 5>> ELSE <<3>>]
PlanMulti == [p \in Producers |-> CASE p = "pa1" -> <<7, 5>>
                                  [] p = "pa2" -> <<11>>
                                  [] OTHER -> <<3>>]
PlanA == [p \in Producers |-> IF p \in PA THEN <<7, 5>> ELSE <<>>]
PlanB == [p \in Producers |-> IF p \in PB THEN <<3, 5>> ELSE <<>>]
PlanZero == [p \in Producers |-> <<>>]

VARIABLES phase, nextJob, held, q, putLog, getLog, doneCount,
          mutex, owner, empty, quota, ready, closed, closing, closePhase

vars == <<phase, nextJob, held, q, putLog, getLog, doneCount,
          mutex, owner, empty, quota, ready, closed, closing, closePhase>>

Init == /\ phase = [a \in Children |-> "wait"]
        /\ nextJob = [p \in Producers |-> 1]
        /\ held = [c \in Consumers |-> 0]
        /\ q = [t \in Kinds |-> <<>>]
        /\ putLog = q /\ getLog = q
        /\ doneCount = [id \in Tasks |-> 0]
        /\ mutex = 1 /\ owner = None
        /\ empty = K /\ quota = [t \in Kinds |-> K - 1]
        /\ ready = [t \in Kinds |-> 0] /\ closed = [t \in Kinds |-> FALSE]
        /\ closing = None /\ closePhase = "idle"

\* Finite delays and the mutex-only REQ/DONE/REAP logging are abstracted away.
\* REAP is linearized at the log step, after waitpid has returned.
PutAcquire(p) ==
    LET t == Kind(p) IN
    /\ phase[p] = "wait" /\ nextJob[p] <= Len(Plan[p])
    /\ quota[t] > 0 /\ empty > 0 /\ mutex = 1
    /\ phase' = [phase EXCEPT ![p] = "putReserved"]
    /\ quota' = [quota EXCEPT ![t] = @ - 1] /\ empty' = empty - 1
    /\ mutex' = 0 /\ owner' = p
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, ready, closed,
                   closing, closePhase>>

PutCommit(p) ==
    LET t == Kind(p) IN
    /\ phase[p] = "putReserved" /\ owner = p
    /\ LET id == Plan[p][nextJob[p]] IN
       /\ q' = [q EXCEPT ![t] = Append(@, id)]
       /\ putLog' = [putLog EXCEPT ![t] = Append(@, id)]
    /\ nextJob' = [nextJob EXCEPT ![p] = @ + 1]
    /\ phase' = [phase EXCEPT ![p] = "putStored"]
    /\ UNCHANGED <<held, getLog, doneCount, mutex, owner, empty, quota, ready, closed,
                   closing, closePhase>>

PutPublish(p) ==
    /\ phase[p] = "putStored" /\ owner = p
    /\ phase' = [phase EXCEPT ![p] = "wait"]
    /\ ready' = [ready EXCEPT ![Kind(p)] = @ + 1]
    /\ mutex' = 1 /\ owner' = None
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, empty, quota, closed,
                   closing, closePhase>>

ProducerExit(p) ==
    /\ phase[p] = "wait" /\ nextJob[p] = Len(Plan[p]) + 1
    /\ phase' = [phase EXCEPT ![p] = "exited"]
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, mutex, owner, empty,
                   quota, ready, closed, closing, closePhase>>

GetAcquire(c) ==
    LET t == Kind(c) IN
    /\ phase[c] = "wait" /\ ready[t] > 0 /\ mutex = 1
    /\ ready' = [ready EXCEPT ![t] = @ - 1]
    /\ phase' = [phase EXCEPT ![c] = "getReserved"]
    /\ mutex' = 0 /\ owner' = c
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, empty, quota, closed,
                   closing, closePhase>>

GetCommit(c) ==
    LET t == Kind(c) IN
    /\ phase[c] = "getReserved" /\ owner = c /\ q[t] # <<>>
    /\ held' = [held EXCEPT ![c] = Head(q[t])]
    /\ getLog' = [getLog EXCEPT ![t] = Append(@, Head(q[t]))]
    /\ q' = [q EXCEPT ![t] = Tail(@)]
    /\ phase' = [phase EXCEPT ![c] = "getTaken"]
    /\ UNCHANGED <<nextJob, putLog, doneCount, mutex, owner, empty, quota, ready, closed,
                   closing, closePhase>>

GetRelease(c) ==
    /\ phase[c] = "getTaken" /\ owner = c
    /\ phase' = [phase EXCEPT ![c] = "work"]
    /\ empty' = empty + 1 /\ quota' = [quota EXCEPT ![Kind(c)] = @ + 1]
    /\ mutex' = 1 /\ owner' = None
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, ready, closed,
                   closing, closePhase>>

Done(c) ==
    /\ phase[c] = "work" /\ mutex = 1
    /\ doneCount' = [doneCount EXCEPT ![held[c]] = @ + 1]
    /\ held' = [held EXCEPT ![c] = 0] /\ phase' = [phase EXCEPT ![c] = "wait"]
    /\ UNCHANGED <<nextJob, q, putLog, getLog, mutex, owner, empty, quota, ready, closed,
                   closing, closePhase>>

ExitCommit(c) ==
    LET t == Kind(c) IN
    /\ phase[c] = "getReserved" /\ owner = c /\ q[t] = <<>> /\ closed[t]
    /\ phase' = [phase EXCEPT ![c] = "exitPermit"]
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, mutex, owner, empty,
                   quota, ready, closed, closing, closePhase>>

ConsumerExit(c) ==
    /\ phase[c] = "exitPermit" /\ owner = c
    /\ phase' = [phase EXCEPT ![c] = "exited"]
    /\ mutex' = 1 /\ owner' = None
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, empty, quota, ready,
                   closed, closing, closePhase>>

Reap(a) ==
    /\ closing = None /\ mutex = 1 /\ phase[a] = "exited"
    /\ phase' = [phase EXCEPT ![a] = "reaped"]
    /\ closing' = IF a \in Producers /\
                    (\A p \in ProducersOf(Kind(a)) : p = a \/ phase[p] = "reaped")
                  THEN Kind(a) ELSE None
    /\ UNCHANGED <<nextJob, held, q, putLog, getLog, doneCount, mutex, owner, empty,
                   quota, ready, closed, closePhase>>

CloseAcquire ==
    /\ closing \in Kinds /\ closePhase = "idle" /\ mutex = 1
    /\ closePhase' = "lock" /\ owner' = Parent /\ mutex' = 0
    /\ UNCHANGED <<phase, nextJob, held, q, putLog, getLog, doneCount, empty, quota,
                   ready, closed, closing>>

CloseCommit ==
    /\ owner = Parent /\ closePhase = "lock"
    /\ closePhase' = "marked" /\ closed' = [closed EXCEPT ![closing] = TRUE]
    /\ UNCHANGED <<phase, nextJob, held, q, putLog, getLog, doneCount, mutex, owner,
                   empty, quota, ready, closing>>

ClosePublish ==
    /\ owner = Parent /\ closePhase = "marked"
    /\ ready' = [ready EXCEPT ![closing] = @ + Cardinality(ConsumersOf(closing))]
    /\ closing' = None /\ closePhase' = "idle"
    /\ mutex' = 1 /\ owner' = None
    /\ UNCHANGED <<phase, nextJob, held, q, putLog, getLog, doneCount, empty, quota, closed>>

Progress ==
    \/ \E p \in Producers : PutAcquire(p) \/ PutCommit(p) \/ PutPublish(p) \/ ProducerExit(p)
    \/ \E c \in Consumers : GetAcquire(c) \/ GetCommit(c) \/ GetRelease(c) \/ Done(c)
                           \/ ExitCommit(c) \/ ConsumerExit(c)
    \/ \E a \in Children : Reap(a)
    \/ CloseAcquire \/ CloseCommit \/ ClosePublish

Terminal == /\ \A a \in Children : phase[a] = "reaped"
            /\ \A t \in Kinds : closed[t]
            /\ closing = None
Next == Progress \/ (Terminal /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Progress)

PPhases == {"wait", "putReserved", "putStored", "exited", "reaped"}
CPhases == {"wait", "getReserved", "getTaken", "work", "exitPermit", "exited", "reaped"}
TaskSeq(s) == /\ DOMAIN s = 1..Len(s) /\ Range(s) \subseteq Tasks

TypeInvariant ==
    /\ DOMAIN phase = Children
    /\ \A p \in Producers : phase[p] \in PPhases /\ nextJob[p] \in 1..(Len(Plan[p]) + 1)
    /\ \A c \in Consumers : phase[c] \in CPhases
         /\ IF phase[c] \in {"work", "getTaken"} THEN held[c] \in Tasks ELSE held[c] = 0
    /\ DOMAIN nextJob = Producers /\ DOMAIN held = Consumers
    /\ DOMAIN q = Kinds /\ DOMAIN putLog = Kinds /\ DOMAIN getLog = Kinds
    /\ \A t \in Kinds : TaskSeq(q[t]) /\ TaskSeq(putLog[t]) /\ TaskSeq(getLog[t])
    /\ doneCount \in [Tasks -> 0..1]
    /\ mutex \in {0, 1} /\ owner \in Children \cup {None, Parent}
    /\ empty \in 0..K /\ quota \in [Kinds -> 0..(K - 1)]
    /\ ready \in [Kinds -> Nat] /\ closed \in [Kinds -> BOOLEAN]
    /\ closing \in Kinds \cup {None} /\ closePhase \in {"idle", "lock", "marked"}

CapacityInvariant == /\ \A t \in Kinds : Len(q[t]) < K
                     /\ Len(q["A"]) + Len(q["B"]) <= K

LockHolders == {a \in Children : phase[a] \in
                  {"putReserved", "putStored", "getReserved", "getTaken", "exitPermit"}}
               \cup (IF closePhase = "idle" THEN {} ELSE {Parent})
MutualExclusion == IF mutex = 1 THEN owner = None /\ LockHolders = {}
                   ELSE owner # None /\ LockHolders = {owner}

Unproduced == UNION {Range(SubSeq(Plan[p], nextJob[p], Len(Plan[p]))) : p \in Producers}
Occ(s, id) == Cardinality({i \in DOMAIN s : s[i] = id})
TaskConservation ==
    \A id \in Tasks :
       (IF id \in Unproduced THEN 1 ELSE 0) + Occ(q["A"], id) + Occ(q["B"], id)
       + Cardinality({c \in Consumers : held[c] = id}) + doneCount[id] = 1

NoDuplicatePut == \A t \in Kinds : Len(putLog[t]) = Cardinality(Range(putLog[t]))
NoDuplicateGet == \A t \in Kinds : Len(getLog[t]) = Cardinality(Range(getLog[t]))
NoDuplicateDone == \A id \in Tasks : doneCount[id] <= 1
TypeIsolation ==
    /\ \A t \in Kinds : \A id \in Range(q[t]) \cup Range(putLog[t]) \cup Range(getLog[t]) :
         TaskKind(id) = t
    /\ \A c \in Consumers : held[c] # 0 => TaskKind(held[c]) = Kind(c)
FIFOInvariant == \A t \in Kinds : putLog[t] = getLog[t] \o q[t]
ProducerOrder == \A p \in Producers :
    SelectSeq(putLog[Kind(p)], LAMBDA id : id \in Range(Plan[p])) =
        SubSeq(Plan[p], 1, nextJob[p] - 1)

PCount(t, state) == Cardinality({p \in ProducersOf(t) : phase[p] = state})
CCount(t, state) == Cardinality({c \in ConsumersOf(t) : phase[c] = state})
SlotDebit(t) == Len(q[t]) + PCount(t, "putReserved") + CCount(t, "getTaken")
Issued(t) == IF closed[t] /\ ~(closing = t /\ closePhase = "marked")
             THEN Cardinality(ConsumersOf(t)) ELSE 0
Burned(t) == CCount(t, "exitPermit") + CCount(t, "exited") + CCount(t, "reaped")
ResourceConservation ==
    /\ empty + SlotDebit("A") + SlotDebit("B") = K
    /\ \A t \in Kinds :
        /\ quota[t] + SlotDebit(t) = K - 1
        /\ ready[t] + CCount(t, "getReserved") =
               Len(q[t]) - PCount(t, "putStored") + Issued(t) - Burned(t)

AllProducersReaped(t) == \A p \in ProducersOf(t) : phase[p] = "reaped"
ExitedPhases == {"exited", "reaped"}
NoPrematureExit ==
    /\ \A t \in Kinds : closed[t] => AllProducersReaped(t)
    /\ \A p \in Producers : phase[p] \in ExitedPhases => nextJob[p] = Len(Plan[p]) + 1
    /\ \A c \in Consumers : phase[c] \in ExitedPhases \cup {"exitPermit"} =>
           closed[Kind(c)] /\ q[Kind(c)] = <<>> /\ held[c] = 0

NoNonterminalDeadlock == Terminal \/ ENABLED Progress
\* Include concrete state predicates, also when the set of tasks is empty.
AllTasksDone == /\ \A id \in Tasks : doneCount[id] = 1
                /\ \A t \in Kinds : q[t] = <<>>
                /\ \A c \in Consumers : held[c] = 0
EventuallyAllTasksDone == <>AllTasksDone
EventuallyAllConsumersExited == <>(\A c \in Consumers : phase[c] \in ExitedPhases)
EventuallyAllChildrenReaped == <>Terminal
=============================================================================
