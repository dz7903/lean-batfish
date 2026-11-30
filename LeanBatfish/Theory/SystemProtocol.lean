import LeanBatfish.Theory.Protocol

/-!
# Any routing system as a protocol

A `System` gives a router's update as one function of all the states it reads; a `Protocol`
spells it out link by link. Every system is a protocol whose messages are the senders' states
(`System.toProtocol`): during an update, a router keeps the state each other router sent it
(its *slot*) and, after each message, recomputes the system's update from what it has so far,
reading the routers it has not heard from yet as `empty`. Messages commute, because a slot
does not depend on the order it is filled in (a router heard from twice with different states
reads as `empty`; an update never does that). Once an update has merged the message of every
other router, its state is the system's update, so the protocol's runs are the system's.
-/

namespace LeanBatfish.Theory

/-- What a router has heard from one other router during an update. -/
inductive Slot (α : Type) where
  | empty
  | one (a : α)
  | many
  deriving DecidableEq

namespace Slot

variable {α : Type} [DecidableEq α]

/-- Hearing `a`: a second, different state makes the slot `many`. -/
def add : Slot α → α → Slot α
  | empty, a => one a
  | one b, a => if a = b then one b else many
  | many, _ => many

/-- The state heard, or `d` when there is not exactly one. -/
def get (d : α) : Slot α → α
  | one a => a
  | _ => d

end Slot

namespace System

variable {n : Nat} (S : System n)

/-- A router's state during an update of `S` run as a protocol: the system's state so far
(`cur`), the router's own state when the update started, its input (`none` outside an update),
and what it has heard from each other router. -/
structure Acc where
  cur : S.State
  own : S.State
  input : Option S.Input
  slots : Fin n → Slot S.State

variable {S} [DecidableEq S.State] (empty : S.State)

/-- The states an update reads so far: its own, and the states heard from the others. -/
def Acc.read (v : Fin n) (a : S.Acc) : Fin n → S.State :=
  fun w => if w = v then a.own else (a.slots w).get empty

/-- Recompute `cur` from what has been heard, during an update. -/
def Acc.recompute (v : Fin n) (a : S.Acc) : S.Acc :=
  match a.input with
  | some x => { a with cur := S.update v (a.read empty v) x }
  | none => a

/-- A state of `S` as a state of the protocol, outside an update. -/
def Acc.lift (s : S.State) : S.Acc := { cur := s, own := s, input := none, slots := fun _ => .empty }

variable (S)

/-- **The system as a protocol**: a router reads every other router, the message from `u` is
`u`'s state, and merging it fills `u`'s slot and recomputes the update. -/
abbrev toProtocol : Protocol n where
  State := S.Acc
  Msg := Fin n × S.State
  Input := S.Input
  nbrs v := (List.finRange n).filter (· ≠ v)
  init v s x := Acc.recompute empty v
    { cur := s.cur, own := s.cur, input := some x, slots := fun _ => .empty }
  transfer u _ s := (u, s.cur)
  merge v a m := Acc.recompute empty v
    { a with slots := fun w => if w = m.1 then (a.slots w).add m.2 else a.slots w }

end System

end LeanBatfish.Theory
