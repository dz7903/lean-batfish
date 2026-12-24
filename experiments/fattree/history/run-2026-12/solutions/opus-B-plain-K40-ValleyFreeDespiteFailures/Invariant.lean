import experiments.fattree.runs.trial.Cands

/-! # The invariant holds initially and every update keeps it -/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem containsAs_append (p q : AsPath) (a : Nat) :
    Bgp.AsPath.containsAs (p ++ q) a = (Bgp.AsPath.containsAs p a || Bgp.AsPath.containsAs q a) := by
  simp [Bgp.AsPath.containsAs, Array.any_append]

theorem containsAs_single (a : Nat) : Bgp.AsPath.containsAs #[AsSet.single a] a = true := by
  simp [Bgp.AsPath.containsAs, AsSet.single, Bgp.AsSet.contains]

theorem length_cons_single (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp [AsPath.length, AsSet.single, Array.filter_append]
  omega

theorem asPath_of_bgp {r : Route} {a : BgpAttrs} (h : r.bgp = some a) : r.asPath = a.asPath := by
  simp [Route.asPath, h]

/-- An imported route is good. -/
theorem good_of_imported (hN : netCheck N o = true) {v : Fin N.size} {l : BgpLink}
    (hlc : linkCheck N v l = true) (hs : l.sender < N.size) {r' : Route} {a : BgpAttrs}
    (hg : Good N o ⟨l.sender, hs⟩ r') (ha : r'.bgp = some a) {y : Route}
    (hI : Imported l.session (asn N ⟨l.sender, hs⟩) r' a y)
    (hc : Bgp.AsPath.containsAs (#[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath) (asn N v) =
      false) : Good N o v y := by
  obtain ⟨_, huv, _, _, _, _, _, _, _, _, _, _, _, _, _, hdle, hdown, _⟩ := linkCheck_spec hlc
  have hpa := asPath_of_bgp ha
  have hlow := hg.lower
  rw [hpa] at hlow
  refine ⟨hI.bgp, hI.gen.trans hg.gen, hI.comm, ?_, ?_, ?_⟩
  · rw [hI.path, length_cons_single]; omega
  · intro hlen
    rw [hI.path, length_cons_single] at hlen
    have hdu : dist N ⟨l.sender, hs⟩ + 1 = dist N v := by omega
    have hcu := hg.canon (by rw [hpa]; omega)
    rw [hpa] at hcu
    obtain ⟨hcd, _⟩ := hdown hdu
    unfold Canonical at hcu ⊢
    rw [hI.path, hcd]
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    rw [show (dist N ⟨l.sender, hs⟩) = AsPath.length a.asPath by omega] at hcu
    rw [show (dist N ⟨l.sender, hs⟩) = AsPath.length a.asPath by omega]
    rw [hcu]
    have ht := (routerFacts hN ⟨l.sender, hs⟩).tierOk
    have hdl : dist N ⟨l.sender, hs⟩ = AsPath.length a.asPath := by omega
    simp only [dist] at hdl
    simp [segLab, AsSet.single, lab, ht, dist, hdl]
  · have horig := hg.origin
    by_cases hvo : v = o
    · exfalso
      have huo : (⟨l.sender, hs⟩ : Fin N.size) ≠ o := hvo ▸ huv
      simp only [huo, if_false] at horig
      rw [hpa, ← hvo] at horig
      rw [containsAs_append, horig, Bool.or_true] at hc
      cases hc
    · simp only [hvo, if_false]
      rw [hI.path, containsAs_append]
      by_cases huo : (⟨l.sender, hs⟩ : Fin N.size) = o
      · rw [← huo, containsAs_single]; rfl
      · simp only [huo, if_false] at horig
        rw [hpa] at horig
        rw [horig, Bool.or_true]

end

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

/-- The shape of a successful update. -/
theorem step_shape (hN : netCheck N o = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    {x : Input} {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib (N.routers[v].base ++
        (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  have F := routerFacts hN v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  have hold : N.states Y N.routers[v].index = Y v := by
    rw [F.index, states_lt v.isLt]
  rw [hold] at hospf hisis hbgp hstat hgens
  obtain ⟨p, hp, _⟩ := F.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, cands, hc, hsel, ?_⟩
  simp only [Router.ospfStep, F.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  simp only [Router.isisStep, F.isis, pure, Except.pure, Except.ok.injEq] at hisis
  simp only [Router.activeStatics, F.statics, Router.collect, pure, Except.pure,
    Except.ok.injEq] at hstat
  simp only [Router.generated, F.gens, Array.isEmpty_empty, if_true, pure, Except.pure,
    Except.ok.injEq] at hgens
  subst hospf hisis hstat hgens
  rw [hmain, hp]
  simp

end

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem originGood_spec {y : Route} (h : originGood y = true) :
    y.bgp.isSome = true ∧ y.generated = false ∧ y.communities = {} ∧ y.asPath = #[] ∧
      y.network = dst ∧ y.nonRouting = true := by
  simp only [originGood, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem good_origin (hN : netCheck N o = true) {y : Route} (h : originGood y = true) :
    Good N o o y := by
  obtain ⟨h1, h2, h3, h4, _, _⟩ := originGood_spec h
  have hd := ((routerFacts hN o).origin rfl).2
  refine ⟨h1, h2, h3, by omega, fun _ => ?_, by simp [h4]⟩
  rw [hd, h4]; rfl

/-- Candidates for the destination at a router, under the invariant, are good, and at `o` are
originated. -/
theorem cand_good (hN : netCheck N o = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N o w (Y w)) {p : BgpProcess} (hp : N.routers[v].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) oldMain #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    Good N o v y ∧ (v = o → y.nonRouting = true) ∧ (v ≠ o → y.isBgpRoute = true) := by
  rcases cand_dst hN hY hp h hy hyd with ⟨hvo, hog⟩ | ⟨l, hl, hs, r', hr', hrd, a, ha, hI, hc⟩
  · subst hvo
    exact ⟨good_origin hN hog, fun _ => (originGood_spec hog).2.2.2.2.2, fun h => absurd rfl h⟩
  · have hg := good_of_imported hN ((routerFacts hN v).links l hl) hs ((hY _).best r' hr' hrd)
      ha hI hc
    refine ⟨hg, fun hvo => ?_, fun _ => ?_⟩
    · exfalso
      have := hg.origin
      simp only [hvo, if_true] at this
      have hl := hI.path
      rw [this] at hl
      have := congrArg Array.size hl
      simp at this
      omega
    · simp [Route.isBgpRoute, hI.bgp, hg.gen]

end

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem inv_empty (v : Fin N.size) : Inv N o v {} :=
  ⟨allFwd_empty, by simp, by simp⟩

theorem states_allFwd {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N o w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).fwd
  · exact allFwd_empty

theorem inv_step (hN : netCheck N o = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N o w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N o v st := by
  have F := routerFacts hN v
  obtain ⟨p, hp, cands, hc, hsel, hmain⟩ := step_shape hN h
  have hbest : ∀ r ∈ st.bgp, r ∈ cands := fun r hr => by
    have : r ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).1 := by
      rw [← hsel]; exact hr
    exact mem_selectBgp (Or.inl this)
  have hbest' : ∀ r ∈ st.bgpBest, r ∈ cands := fun r hr => by
    have : r ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
      rw [← hsel]; exact hr
    exact mem_selectBgp (Or.inr this)
  refine ⟨step_fwd h F.fwd (states_allFwd hY) (by simp), fun r hr hrd =>
    (cand_good hN hY hp hc (hbest' r hr) hrd).1, fun r hr hrd => ?_⟩
  rw [hmain] at hr
  rcases Array.mem_append.mp (mem_mainRib hr) with hb | hf
  · by_cases hvo : v = o
    · simp only [hvo, if_true]; subst hvo; exact hb
    · exact absurd hrd (F.base hvo r hb)
  · obtain ⟨hx, hnr⟩ := Array.mem_filter.mp hf
    have hrc : r ∈ cands := by
      rcases mem_exposed hx with h1 | h1
      · exact hbest r h1
      · exact hbest' r h1
    have hcg := cand_good hN hY hp hc hrc hrd
    by_cases hvo : v = o
    · exfalso
      have := hcg.2.1 hvo
      simp [this] at hnr
    · simp only [hvo, if_false]
      exact hcg.2.2 hvo

theorem inv_update (hN : netCheck N o = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N o w (Y w)) :
    Inv N o v (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  show Inv N o v (N.routers[v].update N.routers (N.states Y) #[])
  unfold Router.update
  split
  · rename_i st h
    exact inv_step hN hY h
  · rw [(routerFacts hN v).index, states_lt v.isLt]
    exact hY v

end

end FatTreeVF
