import LeanBatfishLib.Lemmas.Theory.Protocol
import LeanBatfish.Theory.SystemProtocol

/-!
# Facts about a system run as a protocol

`System.toProtocol` merges commute (`toProtocol_commutes`); its update, read through `cur`, is
the system's update (`toProtocol_update`); so are its runs from lifted states
(`toProtocol_run`), and an eventually stable property of the protocol is one of the system
(`eventuallyStableExcept_of_toProtocol`).
-/

namespace LeanBatfish.Theory

namespace Slot

variable {α : Type} [DecidableEq α]

theorem add_comm (s : Slot α) (a b : α) : (s.add a).add b = (s.add b).add a := by
  cases s with
  | empty =>
    simp only [add]
    by_cases h : b = a
    · subst h; rfl
    · simp [h, Ne.symm h]
  | one c =>
    simp only [add]
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb]
  | many => rfl

end Slot

namespace System

variable {n : Nat} {S : System n} {empty : S.State}

theorem Acc.recompute_slots (v : Fin n) (a : S.Acc) (f : Fin n → Slot S.State) :
    Acc.recompute empty v { Acc.recompute empty v a with slots := f } =
      Acc.recompute empty v { a with slots := f } := by
  obtain ⟨cur, own, input, slots⟩ := a
  cases input <;> rfl

@[simp] theorem Acc.recompute_own (v : Fin n) (a : S.Acc) :
    (Acc.recompute empty v a).own = a.own := by
  unfold Acc.recompute; split <;> rfl

@[simp] theorem Acc.recompute_input (v : Fin n) (a : S.Acc) :
    (Acc.recompute empty v a).input = a.input := by
  unfold Acc.recompute; split <;> rfl

@[simp] theorem Acc.recompute_slots' (v : Fin n) (a : S.Acc) :
    (Acc.recompute empty v a).slots = a.slots := by
  unfold Acc.recompute; split <;> rfl

theorem Acc.recompute_cur_some {v : Fin n} {a : S.Acc} {x : S.Input} (h : a.input = some x) :
    (Acc.recompute empty v a).cur = S.update v (a.read empty v) x := by
  unfold Acc.recompute; rw [h]

theorem Acc.recompute_cur_none {v : Fin n} {a : S.Acc} (h : a.input = none) :
    (Acc.recompute empty v a).cur = a.cur := by
  unfold Acc.recompute; rw [h]

variable [DecidableEq S.State]

variable (S empty)

/-- **The protocol's merges commute.** -/
theorem toProtocol_commutes : (S.toProtocol empty).Commutes := by
  intro v a m₁ m₂
  show Acc.recompute empty v { Acc.recompute empty v { a with slots := _ } with slots := _ } =
    Acc.recompute empty v { Acc.recompute empty v { a with slots := _ } with slots := _ }
  rw [Acc.recompute_slots, Acc.recompute_slots]
  congr 2
  funext w
  obtain ⟨u₁, s₁⟩ := m₁
  obtain ⟨u₂, s₂⟩ := m₂
  simp only [Acc.recompute_slots']
  by_cases h₁ : w = u₁ <;> by_cases h₂ : w = u₂
  · subst h₁; subst h₂; simp [Slot.add_comm]
  · subst h₁; simp [h₂]
  · subst h₂; simp [h₁]
  · simp [h₁, h₂]

theorem mem_nbrs {v w : Fin n} : w ∈ (S.toProtocol empty).nbrs v ↔ w ≠ v := by
  simp

theorem nbrs_nodup (v : Fin n) : ((S.toProtocol empty).nbrs v).Nodup :=
  (List.nodup_finRange n).filter _

variable {S empty}

/-- During an update of `v` that has merged the messages of `L`. -/
private structure Merged (v : Fin n) (Y : Fin n → S.Acc) (x : S.Input) (L : List (Fin n))
    (a : S.Acc) : Prop where
  own : a.own = (Y v).cur
  input : a.input = some x
  slots : ∀ w, a.slots w = if w ∈ L then .one (Y w).cur else .empty

private theorem merged_fold (v : Fin n) (Y : Fin n → S.Acc) (x : S.Input) :
    ∀ (l L : List (Fin n)) (a : S.Acc), Merged v Y x L a → (∀ w ∈ l, w ∉ L) → l.Nodup →
      Merged v Y x (L ++ l)
        (l.foldl (fun s u => (S.toProtocol empty).merge v s
          ((S.toProtocol empty).transfer u v (Y u))) a)
  | [], L, a, h, _, _ => by simpa using h
  | u :: l, L, a, h, hd, hnd => by
    simp only [List.foldl_cons]
    have hu : u ∉ L := hd u (List.mem_cons_self ..)
    have := merged_fold v Y x l (L ++ [u])
      ((S.toProtocol empty).merge v a ((S.toProtocol empty).transfer u v (Y u)))
      ⟨by simp [h.own], by simp [h.input], fun w => by
        simp only [Acc.recompute_slots', List.mem_append, List.mem_singleton]
        by_cases hw : w = u
        · subst hw; simp [h.slots, hu, Slot.add]
        · simp [hw, h.slots]⟩
      (fun w hw hwL => by
        rcases List.mem_append.mp hwL with h' | h'
        · exact hd w (List.mem_cons_of_mem _ hw) h'
        · rw [List.mem_singleton] at h'
          subst h'
          exact (List.nodup_cons.mp hnd).1 hw)
      (List.nodup_cons.mp hnd).2
    simpa using this

/-- **The protocol's update is the system's**, read through `cur`. -/
theorem toProtocol_update (v : Fin n) (Y : Fin n → S.Acc) (x : S.Input) :
    ((S.toProtocol empty).update v Y x).cur = S.update v (fun w => (Y w).cur) x := by
  have h := merged_fold (S := S) (empty := empty) v Y x ((S.toProtocol empty).nbrs v) []
    ((S.toProtocol empty).init v (Y v) x)
    ⟨by simp, by simp, fun w => by simp⟩
    (by simp) (nbrs_nodup S empty v)
  simp only [List.nil_append] at h
  replace h : Merged v Y x ((S.toProtocol empty).nbrs v) ((S.toProtocol empty).update v Y x) := h
  have hcur : ((S.toProtocol empty).update v Y x) =
      Acc.recompute empty v ((S.toProtocol empty).update v Y x) := by
    -- The update ends with a recompute: the start is one, and so is each merge.
    unfold Protocol.update
    generalize (S.toProtocol empty).nbrs v = l
    suffices ∀ (l : List (Fin n)) (a : S.Acc), a = Acc.recompute empty v a →
        l.foldl (fun s u => (S.toProtocol empty).merge v s
          ((S.toProtocol empty).transfer u v (Y u))) a =
        Acc.recompute empty v (l.foldl (fun s u => (S.toProtocol empty).merge v s
          ((S.toProtocol empty).transfer u v (Y u))) a) from
      this l _ (by simp only; obtain ⟨⟩ := Y v; rfl)
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons u l ih =>
      intro a _
      refine ih _ ?_
      simp only
      generalize ({ a with slots := _ } : S.Acc) = b
      obtain ⟨cur, own, input, slots⟩ := b
      cases input <;> rfl
  rw [hcur, Acc.recompute_cur_some h.input]
  congr 1
  funext w
  simp only [Acc.read]
  by_cases hw : w = v
  · subst hw; simp [h.own]
  · simp [hw, h.slots, Slot.get]

/-- **The protocol's runs are the system's**, from lifted states. -/
theorem toProtocol_run (ψ : Schedule n) (env : S.Env) (X : S.States) :
    ∀ t v, ((S.toProtocol empty).toSystem.run ψ env (fun v => Acc.lift (X v)) t v).cur =
      S.run ψ env X t v := by
  suffices ∀ t, ∀ s ≤ t, ∀ v, ((S.toProtocol empty).toSystem.run ψ env
      (fun v => Acc.lift (X v)) s v).cur = S.run ψ env X s v from fun t => this t t (Nat.le_refl _)
  intro t
  induction t with
  | zero =>
    intro s hs v
    rw [Nat.le_zero.mp hs, System.run, System.run]
    rfl
  | succ t ih =>
    intro s hs v
    rcases Nat.lt_or_ge s (t + 1) with hlt | hge
    · exact ih s (by omega) v
    · obtain rfl : s = t + 1 := by omega
      rw [System.run, System.run]
      dsimp only
      by_cases ha : ψ.active (t + 1) v = true
      · simp only [ha, ↓reduceIte]
        show ((S.toProtocol empty).update v _ _).cur = _
        rw [toProtocol_update]
        congr 1
        funext k
        exact ih _ (ψ.causal _ _ _) k
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ih t (Nat.le_refl _) v

/-- An eventually stable property of the protocol's states, read through `cur`, is one of the
system's. -/
theorem eventuallyStableExcept_of_toProtocol {F : List (Fin n × Fin n)}
    {Adm : Fin n → S.Input → Prop} {X : S.States} {φ : S.States → Prop}
    (h : (S.toProtocol empty).toSystem.EventuallyStableExcept F Adm (fun v => Acc.lift (X v))
      (fun Y => φ fun v => (Y v).cur)) :
    S.EventuallyStableExcept F Adm X φ := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := h ψ hψ env henv
  refine ⟨T, fun t ht => ?_⟩
  have := hT t ht
  simp only at this
  have heq : (fun v => ((S.toProtocol empty).toSystem.run ψ env (fun v => Acc.lift (X v)) t v).cur) =
      S.run ψ env X t := funext (toProtocol_run ψ env X t)
  rwa [heq] at this

end System

end LeanBatfish.Theory
