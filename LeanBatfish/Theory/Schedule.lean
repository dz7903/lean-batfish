/-!
# Schedules

Üresin and Dubois's model of asynchrony, which Daggitt and Griffin use for routing
protocols. Time is discrete. At each time `t` some routers update (`active t i`), and an
update of router `i` uses what each router `k` held at some earlier time
(`dataTime t i k`): messages are delayed, and may be reordered or lost, as long as
information never comes from the future.
-/

namespace LeanBatfish.Theory

/-- An asynchronous schedule for `n` routers. -/
structure Schedule (n : Nat) where
  /-- The routers that update at time `t`. -/
  active : Nat → Fin n → Bool
  /-- `dataTime t i k`: the time of the state of `k` that router `i` uses when it updates
  at time `t`. -/
  dataTime : Nat → Fin n → Fin n → Nat
  causal : ∀ t i k, dataTime (t + 1) i k ≤ t

namespace Schedule

variable {n : Nat}

/-- Every router updates at every time, using the states of the previous time. -/
def synchronous (n : Nat) : Schedule n :=
  { active := fun _ _ => true, dataTime := fun t _ _ => t - 1
    causal := fun t _ _ => by simp }

/-- A fair schedule: every router updates infinitely often, and eventually only uses
information that is arbitrarily recent (Üresin and Dubois's conditions). -/
def Fair (ψ : Schedule n) : Prop :=
  (∀ i t, ∃ t', t < t' ∧ ψ.active t' i = true) ∧
  (∀ i k t, ∃ t', ∀ s, t' ≤ s → t ≤ ψ.dataTime s i k)

/-- Router `i` updates infinitely often. -/
def Live (ψ : Schedule n) (i : Fin n) : Prop := ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true

/-- The link from router `k` to router `i` works: what `i` reads of `k` eventually becomes
arbitrarily recent. -/
def Fresh (ψ : Schedule n) (i k : Fin n) : Prop := ∀ t, ∃ t', ∀ s, t' ≤ s → t ≤ ψ.dataTime s i k

/-- Fair except on the links in `F`, where `(u, v) ∈ F` is the link from `u` to `v`: every
router updates infinitely often, and every other link works. On a link of `F`, what `v` reads
of `u` may stay old forever (the link is down) or come back from time to time (it flaps). -/
def FairExcept (ψ : Schedule n) (F : List (Fin n × Fin n)) : Prop :=
  (∀ i, ψ.Live i) ∧ ∀ u v, (u, v) ∉ F → ψ.Fresh v u

end Schedule

end LeanBatfish.Theory
