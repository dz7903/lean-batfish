import experiments.fattree.runs.trial.Origin

/-!
# Runs

Under a schedule fair except on the failed links: `Inv` holds at all times; every router
eventually keeps its connected routes; `edge0_0` eventually stays in `P`; and `P` spreads one
working link at a time along a chain of increasing distance.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem run_succ' {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat)
    (i : Fin n) : S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

section

variable (ψ : Schedule network.size) (env : network.system.Env)

/-- The states of the run. -/
abbrev Xs (t : Nat) : Fin network.size → RouterState := network.system.run ψ env network.init t

theorem run_succ (t : Nat) (i : Fin network.size) :
    Xs ψ env (t + 1) i = if ψ.active (t + 1) i then
      network.system.update i (fun k => Xs ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else Xs ψ env t i := by
  exact run_succ' network.system ψ env network.init t i

variable {env}

theorem inv_run (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t i, Inv i.val (Xs ψ env t i) :=
  System.run_invariant_adm _ (Quiet network) (fun i x => Inv i.val x) network.init
    (fun _ => inv_empty _)
    (fun i Y x hx hY => by
      have : x = #[] := hx
      subst this
      exact inv_step i Y hY) ψ env henv

/-- If every update of `i` from time `T1` on gives `Q`, and `i` is live, `Q` eventually holds
of `i` forever. -/
theorem ev_update {i : Fin network.size} (hlive : ψ.Live i) (Q : RouterState → Prop) (T1 : Nat)
    (h : ∀ s, T1 ≤ s → ψ.active s i = true →
      Q (network.system.update i (fun k => Xs ψ env (ψ.dataTime s i k) k) (env s i))) :
    ∃ T, ∀ t, T ≤ t → Q (Xs ψ env t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T1
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [Nat.add_zero, run_succ, if_pos hact]
    exact h _ (by omega) hact
  | succ d ih =>
    rw [← Nat.add_assoc, run_succ]
    split
    · rename_i ha
      exact h _ (by omega) ha
    · exact ih (by omega)

/-- Eventually, router `i` reads states of `k` from time `T` on. -/
theorem fresh_after {i k : Fin network.size} (hf : ψ.Fresh i k) (A : RouterState → Prop) {T : Nat}
    (hA : ∀ t, T ≤ t → A (Xs ψ env t k)) :
    ∃ T1, ∀ s, T1 ≤ s → A (Xs ψ env (ψ.dataTime s i k) k) := by
  obtain ⟨t', ht'⟩ := hf T
  exact ⟨t', fun s hs => hA _ (ht' s hs)⟩

end

/-! ## Failed links -/

theorem link_ne {i j : Fin network.size} (h : FatTree.Link network i j) : i ≠ j := by
  obtain ⟨l, hl, hs⟩ := h
  rw [getFin] at hl
  have hl' : l ∈ links i.val := hl
  have f := linkFacts hl'
  intro he
  subst he
  exact f.ne hs

theorem not_self_bothWays {F : List (Fin network.size × Fin network.size)}
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (k : Fin network.size) :
    (k, k) ∉ FatTree.bothWays network F := by
  intro h
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := h
  have := link_ne (hF _ hab)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact this rfl

/-- Link `f` is the link between `p.1` and `p.2`. -/
def hitsPair (f : Fin network.size × Fin network.size) (p : Nat × Nat) : Bool :=
  sameLink (f.1.val, f.2.val) p

def hitsB (f : Fin network.size × Fin network.size) (c : List Nat) : Bool := (pairs c).any (hitsPair f)

theorem not_bothWays {F : List (Fin network.size × Fin network.size)} {c : List Nat}
    (hc : ∀ f ∈ F, hitsB f c = false) {u v : Fin network.size} (huv : (u.val, v.val) ∈ pairs c) :
    (u, v) ∉ FatTree.bothWays network F := by
  intro h
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := h
  have := hc _ hab
  simp only [hitsB, List.any_eq_false] at this
  have := this _ huv
  simp only [hitsPair, sameLink] at this
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at this

/-! ## Pigeonhole -/

theorem sameLink_of_hits {f : Fin network.size × Fin network.size} {a b : Nat × Nat}
    (ha : hitsPair f a = true) (hb : hitsPair f b = true) : sameLink a b = true := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [hitsPair, sameLink, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha hb ⊢
  omega

theorem not_both_hit {f : Fin network.size × Fin network.size} {c d : List Nat}
    (hd : disjointB c d = true) (hc : hitsB f c = true) : hitsB f d = false := by
  simp only [hitsB, List.any_eq_true] at hc
  obtain ⟨a, ha, hfa⟩ := hc
  simp only [hitsB, List.any_eq_false]
  intro b hb hfb
  simp only [disjointB, List.all_eq_true, Bool.not_eq_true'] at hd
  have := hd a ha b hb
  rw [sameLink_of_hits hfa (by simpa using hfb)] at this
  cases this

theorem filter_len (f : Fin network.size × Fin network.size) :
    ∀ cs : List (List Nat), pairwiseDisjointB cs = true →
      cs.length ≤ (cs.filter (fun c => !hitsB f c)).length + 1 ∧
      pairwiseDisjointB (cs.filter (fun c => !hitsB f c)) = true
  | [], _ => by simp [pairwiseDisjointB]
  | c :: cs, h => by
    simp only [pairwiseDisjointB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := filter_len f cs hrest
    by_cases hc : hitsB f c = true
    · have hnone : cs.filter (fun c => !hitsB f c) = cs :=
        List.filter_eq_self.mpr fun d hd => by simp [not_both_hit (hall d hd) hc]
      simp only [List.filter_cons, hc, Bool.not_true, Bool.false_eq_true, ite_false, hnone]
      rw [hnone] at ih2
      exact ⟨by simp, ih2⟩
    · simp only [Bool.not_eq_true] at hc
      simp only [List.filter_cons, hc, Bool.not_false, ite_true, List.length_cons]
      refine ⟨by omega, ?_⟩
      simp only [pairwiseDisjointB, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun d hd => hall d (List.mem_filter.mp hd).1, ih2⟩

theorem pigeonhole : ∀ (F : List (Fin network.size × Fin network.size)) (cs : List (List Nat)),
    F.length < cs.length → pairwiseDisjointB cs = true →
    ∃ c ∈ cs, ∀ f ∈ F, hitsB f c = false
  | [], cs, hlen, _ => by
    obtain ⟨c, cs', rfl⟩ : ∃ c cs', cs = c :: cs' := by
      cases cs with
      | nil => simp at hlen
      | cons c cs' => exact ⟨c, cs', rfl⟩
    exact ⟨c, by simp, by simp⟩
  | f :: F, cs, hlen, hd => by
    obtain ⟨h1, h2⟩ := filter_len f cs hd
    simp only [List.length_cons] at hlen
    obtain ⟨c, hc, hcF⟩ := pigeonhole F _ (by omega) h2
    obtain ⟨hcm, hcf⟩ := List.mem_filter.mp hc
    refine ⟨c, hcm, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simpa using hcf
    · exact hcF g hg

/-! ## Valley-free from shortest paths -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem hostOf_eq (i : Fin network.size) : FatTree.hostOf network i = (R i.val).config.hostname := by
  unfold FatTree.hostOf R
  rw [getFin]

theorem final (e : Fin network.size) (he : FatTree.IsEdge network e) {x : RouterState}
    (hP : P e x) (hI : Inv e x) :
    (∃ r, FatTree.Selects x r) ∧ ∀ r, FatTree.Selects x r → FatTree.ValleyFree network e r := by
  obtain ⟨_, ⟨r, hr, hrd⟩, hlen⟩ := hP
  refine ⟨⟨r, hr, hrd⟩, fun r ⟨hr, hrd⟩ => ?_⟩
  obtain ⟨b, hb, hw, _, _⟩ := hI r hr hrd
  have g := routerFacts (fin_lt e)
  have ht : FatTree.tier (FatTree.hostOf network e) = some (tierv e) := by
    rw [hostOf_eq]; exact g.tier
  have h0 : tierv e = 0 := by
    have := he
    unfold FatTree.IsEdge at this
    rw [ht] at this
    simpa using this
  have hl := hlen r hr hrd
  rw [asPath_of hb, length_of_walk hw] at hl
  have hts := walk_tiers _ _ hw hl
  refine ⟨seqT e ++ [0], ?_, upThenDown_of (g.edge h0).1⟩
  change (do
    let ts ← r.asPath.toList.reverse.mapM segTier
    let t ← FatTree.tier (FatTree.hostOf network e)
    pure (ts ++ [t])) = _
  rw [asPath_of hb, hts, ht, h0]
  rfl

end FatTree.Plain.K12.Sol
