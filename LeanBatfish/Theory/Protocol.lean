import LeanBatfish.Theory.Dynamics

/-!
# Protocols: transfer and merge

A routing system whose update is spelled out link by link, as in the networks of CB-Ver
(Zhang, Alberdingk Thijm, Walker and Gupta, FMCAD 2026). Each router `v` reads the routers
`nbrs v`. Over the link from `u` to `v`, `u`'s state becomes a message to `v` (`transfer u v`:
`u`'s export, the link, `v`'s import). An update of `v` starts from what `v` holds on its own
(`init`, from its own state and its input from outside the network) and merges in the message
of each link, one after the other (`merge`).

In the paper a state is one route, `init v` is the route `v` originates, and merging is
choosing the better route. Here they are arbitrary, but when the order in which messages
are merged does not matter (`Commutes`), proofs can reason about one link at a time.
-/

namespace LeanBatfish.Theory

/-- A protocol over `n` routers, given by its transfer and merge functions. -/
structure Protocol (n : Nat) where
  /-- What one router holds. -/
  State : Type
  /-- What one router sends another over a link. -/
  Msg : Type
  /-- What one router receives from outside the network at one time. -/
  Input : Type
  /-- The routers that router `v` reads: the senders of its links. -/
  nbrs : Fin n → List (Fin n)
  /-- Where an update of router `v` starts: from its own state and its input. -/
  init : Fin n → State → Input → State
  /-- The message over the link from `u` to `v` when `u` is in a given state. -/
  transfer : (u v : Fin n) → State → Msg
  /-- Router `v` merges a message into the state built so far. -/
  merge : Fin n → State → Msg → State

namespace Protocol

variable {n : Nat} (P : Protocol n)

/-- Router `v`'s new state, from the states `Y` it reads and its input `x`: start from `init`,
then merge the message of each link. -/
def update (v : Fin n) (Y : Fin n → P.State) (x : P.Input) : P.State :=
  (P.nbrs v).foldl (fun s u => P.merge v s (P.transfer u v (Y u))) (P.init v (Y v) x)

/-- The protocol as a routing system. -/
abbrev toSystem : System n where
  State := P.State
  Input := P.Input
  update := P.update

/-- The order in which a router merges messages does not matter. -/
def Commutes : Prop :=
  ∀ v s m₁ m₂, P.merge v (P.merge v s m₁) m₂ = P.merge v (P.merge v s m₂) m₁

end Protocol

end LeanBatfish.Theory
