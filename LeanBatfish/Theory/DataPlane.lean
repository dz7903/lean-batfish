import LeanBatfish.Theory.Dynamics

/-!
# Data planes

The control plane computes routes so that routers can forward packets. How a router
forwards depends only on its own state (its forwarding table, and the tunnels it has up),
so the routers' states at a time determine the *data plane* at that time, and a run of a
routing system gives a data plane that changes over time.

A router may rewrite the packets it forwards: a tunnel wraps a packet in an outer header,
and the router at the other end unwraps it. So a hop says both where the packet goes and
what it is when it gets there, and a path follows a packet through its changes.

A packet crosses the data plane of one time: forwarding tables do not change while a
packet is in flight. Isolation *at any time* then says that no packet is ever delivered
whatever the schedule and environment; reachability *at convergence* is about the data
plane of a stable state.
-/

namespace LeanBatfish.Theory

/-- What a router can do with a packet. -/
inductive Hop (n : Nat) (Packet : Type)
  /-- Send packet `p` to router `j`: the packet received, or what the router made of it. -/
  | forward (j : Fin n) (p : Packet)
  /-- Accept it: the packet is addressed to this router. -/
  | accept
  /-- Drop it: there is no route, or the route discards. -/
  | drop
  /-- Send it out of the network, to a host or router that is not modeled. -/
  | exit
  deriving DecidableEq, Repr

/-- A data plane: what each router can do with each packet. Several hops mean the router
may use any of them (equal-cost multipath). -/
abbrev DataPlane (n : Nat) (Packet : Type) := Fin n → Packet → List (Hop n Packet)

namespace DataPlane

variable {n : Nat} {Packet : Type} (F : DataPlane n Packet)

/-- `F.Path i p j q`: packet `p` at router `i` can arrive at router `j` as packet `q`. -/
inductive Path : Fin n → Packet → Fin n → Packet → Prop
  | refl (i : Fin n) (p : Packet) : Path i p i p
  | step {i j k : Fin n} {p q r : Packet} : .forward j q ∈ F i p → Path j q k r → Path i p k r

/-- Packet `p`, starting at router `i`, can be accepted by router `j`. -/
def Delivers (p : Packet) (i j : Fin n) : Prop := ∃ q, F.Path i p j q ∧ .accept ∈ F j q

/-- Packet `p`, starting at router `i`, can leave the network. -/
def Exits (p : Packet) (i : Fin n) : Prop := ∃ j q, F.Path i p j q ∧ .exit ∈ F j q

end DataPlane

/-! ## The data plane of a routing system -/

namespace System

variable {n : Nat} (S : System n) {Packet : Type}

/-- The data plane of states `X`, when router `i` in state `x` forwards by `fwd i x`. -/
def dataPlane (fwd : Fin n → S.State → Packet → List (Hop n Packet)) (X : S.States) :
    DataPlane n Packet :=
  fun i => fwd i (X i)

/-- `Q` holds of the data plane at every time, from initial states `X`, for every schedule
and environment. -/
def Always (fwd : Fin n → S.State → Packet → List (Hop n Packet)) (X : S.States)
    (Q : DataPlane n Packet → Prop) : Prop :=
  ∀ ψ env t, Q (S.dataPlane fwd (S.run ψ env X t))

end System

end LeanBatfish.Theory
