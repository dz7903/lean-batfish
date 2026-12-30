import LeanBatfishLib.Lemmas.Theory.Dynamics
import LeanBatfish.Theory.Protocol

/-!
# Facts about protocols

Facts about a `Protocol`'s update and its runs, used by the CB-graph methods: with merges
that commute, any link's message can be merged last (`Protocol.update_eq_merge`); a property
of a router's state that the start of an update satisfies and every merge keeps holds after
it (`Protocol.update_induction`); and a router that keeps updating, and whose updates
eventually all satisfy a property, eventually satisfies it forever
(`Protocol.eventually_of_updates`).
-/

namespace LeanBatfish.Theory

namespace Protocol

/-! ## Merging in any order -/

section Fold

variable {α β : Type}

/-- A property that holds at the start of a fold and that every step keeps holds at its end. -/
theorem foldl_induction (f : β → α → β) (p : β → Prop) :
    ∀ (l : List α) (b : β), p b → (∀ s a, a ∈ l → p s → p (f s a)) → p (l.foldl f b)
  | [], _, hb, _ => hb
  | a :: l, b, hb, h => foldl_induction f p l (f b a) (h b a (List.mem_cons_self ..) hb)
      fun s a' ha' hs => h s a' (List.mem_cons_of_mem _ ha') hs

/-- With steps that commute, a step at the start of a fold can be taken at its end. -/
theorem foldl_push (f : β → α → β) (hf : ∀ b x y, f (f b x) y = f (f b y) x) (a : α) :
    ∀ (l : List α) (b : β), l.foldl f (f b a) = f (l.foldl f b) a
  | [], _ => rfl
  | x :: l, b => by
    rw [List.foldl_cons, List.foldl_cons, hf b a x, foldl_push f hf a l (f b x)]

/-- With steps that commute, any element's step can be taken last. -/
theorem foldl_erase [DecidableEq α] (f : β → α → β) (hf : ∀ b x y, f (f b x) y = f (f b y) x)
    {a : α} : ∀ (l : List α) (b : β), a ∈ l → l.foldl f b = f ((l.erase a).foldl f b) a
  | [], _, h => by simp at h
  | x :: l, b, h => by
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head, List.foldl_cons, foldl_push f hf]
    · have ha : a ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
      rw [List.erase_cons_tail (by simpa using hx), List.foldl_cons, List.foldl_cons,
        foldl_erase f hf l (f b x) ha]

end Fold

variable {n : Nat} (P : Protocol n)

/-- The merge of the messages of `v`'s links other than the one from `u`, from its start. -/
def mergeOthers (v u : Fin n) (Y : Fin n → P.State) (x : P.Input) : P.State :=
  ((P.nbrs v).erase u).foldl (fun s w => P.merge v s (P.transfer w v (Y w))) (P.init v (Y v) x)

/-- With merges that commute, an update merges the message from `u` last. -/
theorem update_eq_merge (hc : P.Commutes) {v u : Fin n} (hu : u ∈ P.nbrs v)
    (Y : Fin n → P.State) (x : P.Input) :
    P.update v Y x = P.merge v (P.mergeOthers v u Y x) (P.transfer u v (Y u)) :=
  foldl_erase (fun s w => P.merge v s (P.transfer w v (Y w))) (fun _ _ _ => hc v _ _ _) _ _ hu

/-- A property of `v`'s states that its start satisfies and that merging the message of any
of its links keeps holds after its update. -/
theorem update_induction (p : P.State → Prop) {v : Fin n} {Y : Fin n → P.State} {x : P.Input}
    (hinit : p (P.init v (Y v) x))
    (hmerge : ∀ s u, u ∈ P.nbrs v → p s → p (P.merge v s (P.transfer u v (Y u)))) :
    p (P.update v Y x) :=
  foldl_induction _ p _ _ hinit hmerge

/-- `update_induction` for the merge of the other links. -/
theorem mergeOthers_induction (p : P.State → Prop) {v u : Fin n} {Y : Fin n → P.State}
    {x : P.Input} (hinit : p (P.init v (Y v) x))
    (hmerge : ∀ s w, w ∈ P.nbrs v → p s → p (P.merge v s (P.transfer w v (Y w)))) :
    p (P.mergeOthers v u Y x) :=
  foldl_induction _ p _ _ hinit fun s w hw => hmerge s w (List.mem_of_mem_erase hw)

/-- An update of an active router, in a run. -/
theorem run_active {ψ : Schedule n} {env : P.toSystem.Env} {X : Fin n → P.State} {s : Nat}
    {v : Fin n} (ha : ψ.active (s + 1) v = true) :
    P.toSystem.run ψ env X (s + 1) v =
      P.update v (fun k => P.toSystem.run ψ env X (ψ.dataTime (s + 1) v k) k) (env (s + 1) v) := by
  rw [System.run]
  simp only [ha, ↓reduceIte]

/-- A router that is not active keeps its state. -/
theorem run_inactive {ψ : Schedule n} {env : P.toSystem.Env} {X : Fin n → P.State} {s : Nat}
    {v : Fin n} (ha : ¬ψ.active (s + 1) v = true) :
    P.toSystem.run ψ env X (s + 1) v = P.toSystem.run ψ env X s v := by
  rw [System.run]
  simp only [ha, Bool.false_eq_true, ↓reduceIte]

/-- A router that keeps updating, and whose every update after `T` gives a state satisfying
`p`, satisfies `p` from some time on, forever. -/
theorem eventually_of_updates {ψ : Schedule n} {env : P.toSystem.Env} {X : Fin n → P.State}
    {v : Fin n} (p : P.State → Prop) (hlive : ψ.Live v) (T : Nat)
    (h : ∀ s, T ≤ s → ψ.active (s + 1) v = true → p (P.toSystem.run ψ env X (s + 1) v)) :
    ∃ T', ∀ t, T' ≤ t → p (P.toSystem.run ψ env X t v) := by
  obtain ⟨t₀, ht₀, hact⟩ := hlive T
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t₀ = s + 1 := ⟨t₀ - 1, by omega⟩
    exact h s (by omega) hact
  | succ d ih =>
    by_cases ha : ψ.active (t₀ + d + 1) v = true
    · exact h (t₀ + d) (by omega) ha
    · rw [← Nat.add_assoc, P.run_inactive ha]
      exact ih (Nat.le_add_right ..)

end Protocol

namespace Schedule

variable {n : Nat}

theorem Fair.fairExcept {ψ : Schedule n} (h : ψ.Fair) (F : List (Fin n × Fin n)) :
    ψ.FairExcept F :=
  ⟨fun i => h.1 i, fun u v _ => h.2 v u⟩

end Schedule

/-- If each element of a list eventually satisfies `p` forever, they all do from a common
time on. -/
theorem exists_bound {α : Type} (l : List α) (p : α → Nat → Prop)
    (h : ∀ a ∈ l, ∃ T, ∀ t, T ≤ t → p a t) : ∃ T, ∀ a ∈ l, ∀ t, T ≤ t → p a t := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨T₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨T₂, h₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max T₁ T₂, fun b hb t ht => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h₁ t (Nat.le_trans (Nat.le_max_left ..) ht)
    · exact h₂ b hb t (Nat.le_trans (Nat.le_max_right ..) ht)

end LeanBatfish.Theory
