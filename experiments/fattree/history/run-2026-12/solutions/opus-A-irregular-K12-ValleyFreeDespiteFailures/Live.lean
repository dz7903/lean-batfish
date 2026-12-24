import experiments.fattree.runs.trial.Step

/-!
# Runs: along a path of working links, routers become good and stay good
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

attribute [local irreducible] FatTree.Irregular.K12.network

/-! ## Pigeonhole over link-disjoint paths -/

section Pigeon

variable {α : Type} [DecidableEq α]

/-- Two paths share no link, in either direction. -/
def Disj (P Q : List (α × α)) : Prop := ∀ x ∈ P, x ∉ Q ∧ (x.2, x.1) ∉ Q

def Hits (f : α × α) (P : List (α × α)) : Prop := f ∈ P ∨ (f.2, f.1) ∈ P

instance (f : α × α) (P : List (α × α)) : Decidable (Hits f P) := by
  unfold Hits; infer_instance

theorem not_hits_of {f : α × α} {P Q : List (α × α)} (hd : Disj P Q) (hP : Hits f P) :
    ¬ Hits f Q := by
  rintro (hQ | hQ)
  · rcases hP with hP | hP
    · exact (hd f hP).1 hQ
    · exact (hd _ hP).2 hQ
  · rcases hP with hP | hP
    · exact (hd f hP).2 hQ
    · exact (hd _ hP).1 hQ

theorem filter_len (f : α × α) :
    ∀ Ps : List (List (α × α)), Ps.Pairwise Disj →
      Ps.length ≤ (Ps.filter fun P => !decide (Hits f P)).length + 1 := by
  intro Ps
  induction Ps with
  | nil => intro _; simp
  | cons P Ps ih =>
    intro hd
    rw [List.pairwise_cons] at hd
    by_cases hP : Hits f P
    · have hall : (Ps.filter fun Q => !decide (Hits f Q)) = Ps := by
        rw [List.filter_eq_self]
        intro Q hQ
        simpa using not_hits_of (hd.1 Q hQ) hP
      simp [List.filter_cons, hP, hall]
    · have := ih hd.2
      simp [List.filter_cons, hP]
      omega

theorem pigeon : ∀ (F : List (α × α)) (Ps : List (List (α × α))), Ps.Pairwise Disj →
    F.length < Ps.length → ∃ P ∈ Ps, ∀ x ∈ P, x ∉ F ∧ (x.2, x.1) ∉ F
  | [], Ps, _, h => by
    match Ps, h with
    | P :: _, _ => exact ⟨P, List.mem_cons_self, fun _ _ => by simp⟩
  | f :: F, Ps, hd, h => by
    have hlen := filter_len f Ps hd
    have hd' : (Ps.filter fun P => !decide (Hits f P)).Pairwise Disj := hd.filter _
    obtain ⟨P, hP, hPx⟩ := pigeon F _ hd' (by simp at h; omega)
    rw [List.mem_filter] at hP
    have hnh : ¬ Hits f P := by simpa using hP.2
    refine ⟨P, hP.1, fun x hx => ⟨?_, ?_⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with hxf | hxF
      · rw [hxf] at hx; exact hnh (Or.inl hx)
      · exact (hPx x hx).1 hxF
    · intro hm
      rcases List.mem_cons.mp hm with hxf | hxF
      · apply hnh; right; rw [← hxf]; exact hx
      · exact (hPx x hx).2 hxF

end Pigeon

/-! ## Runs -/

section Runs

variable (ψ : Schedule N.size) (env : N.system.Env)

abbrev R (t : Nat) (i : Fin N.size) : RouterState := N.system.run ψ env N.init t i

theorem run_succ_gen {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

theorem run_succ (t : Nat) (i : Fin N.size) :
    R ψ env (t + 1) i = if ψ.active (t + 1) i then
      N.system.update i (fun k => R ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else R ψ env t i :=
  run_succ_gen N.system ψ env N.init t i

/-- A property that every update after `t0` establishes holds from some time on. -/
theorem ev_of_updates (j : Fin N.size) (P : RouterState → Prop) (hlive : ψ.Live j) (t0 : Nat)
    (h : ∀ s, t0 ≤ s → ψ.active (s + 1) j = true →
      P (N.system.update j (fun k => R ψ env (ψ.dataTime (s + 1) j k) k) (env (s + 1) j))) :
    ∃ T, ∀ t, T ≤ t → P (R ψ env t j) := by
  obtain ⟨t1, ht1, hact⟩ := hlive t0
  obtain ⟨s, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
  have key : ∀ d, P (R ψ env (s + 1 + d) j) := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, run_succ, if_pos hact]
      exact h s (by omega) hact
    | succ n ih =>
      rw [← Nat.add_assoc, run_succ]
      split
      · exact h (s + 1 + n) (by omega) ‹_›
      · exact ih
  refine ⟨s + 1, fun t ht => ?_⟩
  have := key (t - (s + 1))
  rwa [Nat.add_sub_cancel' ht] at this

def EvGood (i : Fin N.size) : Prop := ∃ T, ∀ t, T ≤ t → Good (R ψ env t i)

variable {ψ env}
variable (henv : ∀ t i, Quiet N i (env t i))

include henv

theorem env_empty (t : Nat) (i : Fin N.size) : env t i = #[] := henv t i

theorem post_ev (j : Fin N.size) (hlive : ψ.Live j) :
    ∃ T, ∀ t, T ≤ t → Post j (R ψ env t j) := by
  refine ev_of_updates ψ env j _ hlive 0 fun s _ _ => ?_
  rw [env_empty henv]
  obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_eq j
    (fun k => R ψ env (ψ.dataTime (s + 1) j k) k) #[] (by simp)
  rw [hup]
  exact post_step j hst

theorem good_link (u v : Fin N.size) (hpass : linkPass u v = true) (hfresh : ψ.Fresh v u)
    (hself : ψ.Fresh v v) (hlive : ψ.Live v) (hu : EvGood ψ env u) : EvGood ψ env v := by
  obtain ⟨Tu, hTu⟩ := hu
  obtain ⟨Tp, hTp⟩ := post_ev henv v hlive
  obtain ⟨t1, ht1⟩ := hfresh Tu
  obtain ⟨t2, ht2⟩ := hself Tp
  unfold linkPass at hpass
  split at hpass
  case h_2 => cases hpass
  rename_i l hl
  have hlm := Array.mem_of_find?_eq_some hl
  have hls : l.sender = u.val := by simpa using Array.find?_some hl
  refine ev_of_updates ψ env v _ hlive (max t1 t2) fun s hs _ => ?_
  rw [env_empty henv]
  apply recv v _ (fun k => inv_run ψ env henv _ k) l hlm hpass
  · rw [hls]; erw [states_self]
    exact hTu _ (ht1 _ (by omega))
  · exact hTp _ (ht2 _ (by omega))

theorem good_e00 (hself : ψ.Fresh e00 e00) (hlive : ψ.Live e00) : EvGood ψ env e00 := by
  obtain ⟨Tp, hTp⟩ := post_ev henv e00 hlive
  obtain ⟨t2, ht2⟩ := hself Tp
  refine ev_of_updates ψ env e00 _ hlive t2 fun s hs _ => ?_
  rw [env_empty henv]
  apply orig _ (fun k => inv_run ψ env henv _ k)
  exact hTp _ (ht2 _ (by omega))

end Runs

end FatTree.Irregular.K12.Trial
