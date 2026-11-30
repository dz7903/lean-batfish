import LeanBatfish.Theory.Schedule

/-!
# Routing dynamics

A network of `n` routers, each holding a *state* (its routing tables). A router changes
its state only when it updates, and an update looks at the states of the routers (in
practice its neighbors' and its own) and at what the router receives from outside the
network at that time (its *input*: announcements from external peers, for instance).
This is the setting of Daggitt and Griffin, with Üresin and Dubois's asynchronous
iterations, generalized from routing algebras over adjacency matrices (see
`AlgebraDynamics`) to any per-router update; the states of real protocols, such as a
router's OSPF, BGP and main routing tables, fit it directly.

The behavior of the network is then fixed by three things: the initial states, the
schedule (who updates when, on which information), and the environment (the input each
router gets at each time). A property that holds *at any time* holds for every schedule
and every environment; *converged* properties are about stable states, which no update
changes.
-/

namespace LeanBatfish.Theory

/-- A routing system of `n` routers. -/
structure System (n : Nat) where
  /-- What one router holds. -/
  State : Type
  /-- What one router receives from outside the network at one time. -/
  Input : Type
  /-- Router `i`'s new state, from the current states of the routers and its input. -/
  update : Fin n → (Fin n → State) → Input → State

namespace System

variable {n : Nat} (S : System n)

/-- The states of all routers. -/
abbrev States := Fin n → S.State

/-- An environment: the input of each router at each time. -/
abbrev Env := Nat → Fin n → S.Input

/-- One synchronous step: every router updates on the current states, with input `e`. -/
def step (X : S.States) (e : Fin n → S.Input) : S.States := fun i => S.update i X (e i)

/-- A stable state for a constant input `e`: no update changes any router. -/
def Stable (e : Fin n → S.Input) (X : S.States) : Prop := S.step X e = X

/-- `t` synchronous steps with constant input `e`. -/
def iterate (e : Fin n → S.Input) (X : S.States) : Nat → S.States
  | 0 => X
  | t + 1 => S.step (iterate e X t) e

/-- The states at time `t`, from initial states `X`, under schedule `ψ` and environment
`env`. A router that is not active keeps its state. -/
def run (ψ : Schedule n) (env : S.Env) (X : S.States) : Nat → S.States
  | 0 => X
  | t + 1 => fun i =>
    if ψ.active (t + 1) i then
      S.update i (fun k => run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else run ψ env X t i
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_of_le (ψ.causal _ _ _)
  · exact Nat.lt_succ_self _

/-- The run from `X` under `ψ` and `env` reaches `Y` and stays there. -/
def ConvergesTo (ψ : Schedule n) (env : S.Env) (X Y : S.States) : Prop :=
  ∃ t₀, ∀ t, t₀ ≤ t → S.run ψ env X t = Y

/-- *Absolute convergence* for a constant input `e`: from any states, under any fair
schedule, the network reaches the same stable state. -/
def AbsolutelyConvergent (e : Fin n → S.Input) : Prop :=
  ∃ Y, ∀ ψ : Schedule n, ψ.Fair → ∀ X, S.ConvergesTo ψ (fun _ => e) X Y

/-! ## Properties of runs

Two forms of property of a network's behavior: *invariants*, which hold at every time, and
*eventually stable* properties, which hold of the converged state. Both quantify over the
schedule and over the environment, and an environment is *admissible* when every input it
gives satisfies `Adm`: `Adm i x` says that router `i` may receive `x` from outside the
network. A property `P` is about the states of all routers at one time. -/

/-- `P` holds at every time: from states `X`, whatever the schedule, and whatever admissible
input the routers receive. -/
def Invariant (Adm : Fin n → S.Input → Prop) (X : S.States) (P : S.States → Prop) : Prop :=
  ∀ (ψ : Schedule n) (env : S.Env), (∀ t i, Adm i (env t i)) → ∀ t, P (S.run ψ env X t)

/-- `P` is *eventually stable*: from states `X`, under every fair schedule and every admissible
environment, there is a time after which `P` holds forever. This is what "`P` holds of the
converged state" means: it does not assume that the network reaches a single state, only
that the states it keeps visiting all satisfy `P`. -/
def EventuallyStable (Adm : Fin n → S.Input → Prop) (X : S.States) (P : S.States → Prop) :
    Prop :=
  ∀ ψ : Schedule n, ψ.Fair → ∀ env : S.Env, (∀ t i, Adm i (env t i)) →
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t)

/-- `P` is eventually stable even when the links in `F` fail: as `EventuallyStable`, under
every schedule that is fair except on the links in `F` (`Schedule.FairExcept`). -/
def EventuallyStableExcept (F : List (Fin n × Fin n)) (Adm : Fin n → S.Input → Prop)
    (X : S.States) (P : S.States → Prop) : Prop :=
  ∀ ψ : Schedule n, ψ.FairExcept F → ∀ env : S.Env, (∀ t i, Adm i (env t i)) →
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t)

end System

end LeanBatfish.Theory
