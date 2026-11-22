import LeanBatfish.Theory.Dynamics

/-!
# Data planes

The control plane computes routes so that routers can forward packets. How a router
forwards depends only on its own state (its forwarding table), so the routers' states at
a time determine the *data plane* at that time, and a run of a routing system gives a
data plane that changes over time.

A packet crosses the data plane of one time: forwarding tables do not change while a
packet is in flight. Isolation *at any time* then says that no packet is ever delivered
whatever the schedule and environment; reachability *at convergence* is about the data
plane of a stable state.
-/

namespace LeanBatfish.Theory

/-- What a router can do with a packet. -/
inductive Hop (n : Nat)
  /-- Send it to router `j`. -/
  | forward (j : Fin n)
  /-- Accept it: the packet is addressed to this router. -/
  | accept
  /-- Drop it: there is no route, or the route discards. -/
  | drop
  /-- Send it out of the network, to a host or router that is not modeled. -/
  | exit
  deriving DecidableEq, Repr

/-- A data plane: what each router can do with each packet. Several hops mean the router
may use any of them (equal-cost multipath). -/
abbrev DataPlane (n : Nat) (Packet : Type) := Fin n → Packet → List (Hop n)

namespace DataPlane

variable {n : Nat} {Packet : Type} (F : DataPlane n Packet)

/-- `F.Path p i j`: packet `p` can get from router `i` to router `j`. -/
inductive Path (p : Packet) : Fin n → Fin n → Prop
  | refl (i : Fin n) : Path p i i
  | step {i j k : Fin n} : .forward j ∈ F i p → Path p j k → Path p i k

/-- Packet `p`, starting at router `i`, can be accepted by router `j`. -/
def Delivers (p : Packet) (i j : Fin n) : Prop := F.Path p i j ∧ .accept ∈ F j p

/-- Packet `p`, starting at router `i`, can leave the network. -/
def Exits (p : Packet) (i : Fin n) : Prop := ∃ j, F.Path p i j ∧ .exit ∈ F j p

end DataPlane

/-! ## The data plane of a routing system -/

namespace System

variable {n : Nat} (S : System n) {Packet : Type}

/-- The data plane of states `X`, when router `i` in state `x` forwards by `fwd i x`. -/
def dataPlane (fwd : Fin n → S.State → Packet → List (Hop n)) (X : S.States) :
    DataPlane n Packet :=
  fun i => fwd i (X i)

/-- `Q` holds of the data plane at every time, from initial states `X`, for every schedule
and environment. -/
def Always (fwd : Fin n → S.State → Packet → List (Hop n)) (X : S.States)
    (Q : DataPlane n Packet → Prop) : Prop :=
  ∀ ψ env t, Q (S.dataPlane fwd (S.run ψ env X t))

end System

end LeanBatfish.Theory
