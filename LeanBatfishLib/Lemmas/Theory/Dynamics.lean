import LeanBatfish.Theory.Dynamics

/-!
# Facts about routing dynamics

Basic results about runs of a routing system (`LeanBatfish.Theory.System`): synchronous runs
are iterations, stable states are absorbing, and per-router invariants hold at any time.
-/

namespace LeanBatfish.Theory

namespace System

variable {n : Nat} (S : System n)

/-! ## Results -/

/-- Under the synchronous schedule, the run is the synchronous iteration. -/
theorem run_synchronous (e : Fin n → S.Input) (X : S.States) :
    ∀ t, S.run (Schedule.synchronous n) (fun _ => e) X t = S.iterate e X t := by
  intro t
  induction t with
  | zero => rw [run]; rfl
  | succ t ih =>
    funext i
    rw [run]
    show S.update i (fun k => S.run _ _ X t k) (e i) = S.iterate e X (t + 1) i
    rw [ih]
    rfl

/-- A stable state is absorbing: started there, the network stays there under every
schedule. -/
theorem run_stable (e : Fin n → S.Input) (X : S.States) (hX : S.Stable e X)
    (ψ : Schedule n) : ∀ t, S.run ψ (fun _ => e) X t = X := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    match t with
    | 0 => rw [run]
    | t + 1 =>
      funext i
      rw [run]
      dsimp only
      split
      · have : (fun k => S.run ψ (fun _ => e) X (ψ.dataTime (t + 1) i k) k) = X := by
          funext k
          rw [ih _ (Nat.lt_succ_of_le (ψ.causal t i k))]
        rw [this]
        exact congrFun hX i
      · rw [ih t (Nat.lt_succ_self t)]

/-- If the synchronous iteration reaches a state that one more step leaves unchanged,
that state is stable and the iteration stays there. -/
theorem iterate_stable (e : Fin n → S.Input) (X : S.States) (t : Nat)
    (h : S.step (S.iterate e X t) e = S.iterate e X t) :
    S.Stable e (S.iterate e X t) ∧ ∀ s, t ≤ s → S.iterate e X s = S.iterate e X t := by
  refine ⟨h, fun s hs => ?_⟩
  induction s with
  | zero => have : t = 0 := by omega
            subst this; rfl
  | succ s ih =>
    rcases Nat.lt_or_ge s t with hlt | hge
    · have : t = s + 1 := by omega
      subst this; rfl
    · show S.step (S.iterate e X s) e = _
      rw [ih hge, h]

/-- *Invariants hold at any time.* If every router's initial state satisfies `P`, and an
update keeps `P` whenever all routers satisfy it, whatever the input, then `P` holds of
every router at every time, for every schedule and every environment.

The invariant must be a property of each router separately: an update may combine
states from different times, so a property relating several routers' states at the same
time is not preserved in general. -/
theorem run_invariant (P : Fin n → S.State → Prop) (X : S.States) (hX : ∀ i, P i (X i))
    (hupdate : ∀ i (Y : S.States) x, (∀ k, P k (Y k)) → P i (S.update i Y x))
    (ψ : Schedule n) (env : S.Env) : ∀ t i, P i (S.run ψ env X t i) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    match t with
    | 0 => intro i; rw [run]; exact hX i
    | t + 1 =>
      intro i
      rw [run]
      dsimp only
      split
      · exact hupdate i _ _ fun k => ih _ (Nat.lt_succ_of_le (ψ.causal t i k)) k
      · exact ih t (Nat.lt_succ_self t) i

/-- `run_invariant` for admissible environments: an invariant needs to be kept only by the
inputs that `Adm` allows. -/
theorem run_invariant_adm (Adm : Fin n → S.Input → Prop) (P : Fin n → S.State → Prop)
    (X : S.States) (hX : ∀ i, P i (X i))
    (hupdate : ∀ i (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → P i (S.update i Y x))
    (ψ : Schedule n) (env : S.Env) (henv : ∀ t i, Adm i (env t i)) :
    ∀ t i, P i (S.run ψ env X t i) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    match t with
    | 0 => intro i; rw [run]; exact hX i
    | t + 1 =>
      intro i
      rw [run]
      dsimp only
      split
      · exact hupdate i _ _ (henv _ _) fun k => ih _ (Nat.lt_succ_of_le (ψ.causal t i k)) k
      · exact ih t (Nat.lt_succ_self t) i

/-- A property that follows from a per-router invariant is an `Invariant`. -/
theorem invariant_of (Adm : Fin n → S.Input → Prop) (P : Fin n → S.State → Prop)
    (X : S.States) (hX : ∀ i, P i (X i))
    (hupdate : ∀ i (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → P i (S.update i Y x))
    (Q : S.States → Prop) (h : ∀ Y : S.States, (∀ i, P i (Y i)) → Q Y) :
    S.Invariant Adm X Q :=
  fun ψ env henv t => h _ fun i => S.run_invariant_adm Adm P X hX hupdate ψ env henv t i

end System

end LeanBatfish.Theory
