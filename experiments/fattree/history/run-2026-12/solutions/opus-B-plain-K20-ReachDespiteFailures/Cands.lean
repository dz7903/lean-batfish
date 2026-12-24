import experiments.fattree.runs.trial.Origin

/-! The candidates for the destination at a router: good routes, and which they are. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem pathOk_cons {C : Ctx} {a : Nat} {l : AsPath} (hl : PathOk C l) (hd : D C a ≤ l.size) :
    PathOk C (#[AsSet.single a] ++ l) := by
  refine ⟨fun s hs => ?_, fun j hj b hb => ?_⟩
  · rcases Array.mem_append.mp hs with hs | hs
    · simp at hs; subst hs; simp [AsSet.single]
    · exact hl.1 s hs
  · simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hj ⊢
    cases j with
    | zero =>
      simp [AsSet.single] at hb
      subst hb; omega
    | succ j =>
      have : (#[AsSet.single a] ++ l)[j + 1] = l[j]'(by omega) := by
        rw [Array.getElem_append_right (by simp)]; simp
      rw [this] at hb
      have := hl.2 j (by omega) b hb
      omega

theorem containsAs_iff {l : AsPath} {a : Nat} :
    Bgp.AsPath.containsAs l a = true ↔ ∃ s ∈ l, a ∈ s.asns := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true, Array.contains_iff_mem]
  constructor
  · rintro ⟨i, h, hm⟩; exact ⟨_, Array.getElem_mem h, hm⟩
  · rintro ⟨s, hs, hm⟩; obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp hs; exact ⟨i, h, hm⟩

theorem isBgp_bgp {r : Route} (h : r.isBgpRoute = true) : ∃ ra, r.bgp = some ra := by
  simp only [Route.isBgpRoute, Bool.and_eq_true, Option.isSome_iff_exists] at h
  exact h.1

theorem isBgp_gen {r : Route} (h : r.isBgpRoute = true) : r.generated = false := by
  simp only [Route.isBgpRoute, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem asPath_of {r : Route} {ra : BgpAttrs} (h : r.bgp = some ra) : r.asPath = ra.asPath := by
  simp [Route.asPath, h]

theorem routers_get! {N : Network} {i : Nat} (h : i < N.size) : N.routers[i]! = N.routers[i] := by
  simp [h]

theorem states_lt {N : Network} (Y : Fin N.size → RouterState) {i : Nat} (h : i < N.size) :
    N.states Y i = Y ⟨i, h⟩ := by
  simp [Network.states, h]

theorem cand_dst {C : Ctx} {N : Network} (hc : AllFacts C N) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv C N w (Y w)) (v : Fin N.size) {p : BgpProcess} {cands : Array Route}
    (hp : N.routers[v].bgp = some p)
    (h : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
      .ok cands) {y : Route} (hy : y ∈ cands) (hyd : y.network = FatTree.dst) :
    GoodAt C N v y ∧ (v.val = C.e0 → y.asPath = #[]) ∧
    (v.val ≠ C.e0 → ∃ l ∈ N.routers[v].bgpLinks, ∃ hl : l.sender < N.size,
      ∃ r ∈ (Y ⟨l.sender, hl⟩).bgpBest, r.network = FatTree.dst ∧ Imported l.session r y) := by
  obtain ⟨p', hp', hf⟩ := hc.router v
  rw [hp] at hp'; cases hp'
  rcases cand_origin h hy with ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · -- redistributed
    have hxn : x.network = FatTree.dst := (redistribute_network hred) ▸ hyd
    rcases (hY v).2.2 x hx hxn with hg | hb
    · rw [redistribute_bgpRoute hg.1] at hred; cases hred
    · by_cases hv : v.val = C.e0
      · have hr := hf.e0 hv
        unfold redistB at hr
        simp only [Bool.and_eq_true, List.all_eq_true] at hr
        have h1 := hr.1 _ hnm
        simp only [hpol, Array.all_eq_true'] at h1
        have h2 := h1 x hb
        simp only [hxn, bne_self_eq_false, Bool.false_or, hred] at h2
        simp only [goodE0B, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
          beq_iff_eq] at h2
        obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := h2
        refine ⟨⟨by simp [Route.isBgpRoute, hb1, hb2], hb4, by simp [PathOk, hb3], ?_⟩,
          fun _ => hb3, fun h => absurd hv h⟩
        rw [hb3, hv, ← hc.a0, D_a0]; simp
      · exact absurd hxn (hf.ne0 hv x hb)
  · rw [hf.ann] at ha; simp at ha
  · -- learned from a neighbor
    have lf := hf.links l hl
    have hlt : l.sender < N.routers.size := lf.lt
    have hk' : k = N.routers[l.sender] := by
      have : N.routers[l.sender]? = some N.routers[l.sender] := by simp [lf.lt]
      rw [this] at hk; cases hk; rfl
    subst hk'
    rw [← routers_get! lf.lt] at hxs
    obtain ⟨r, hr, hexpr⟩ := exports_from hxs (by simp [Bgp.Session.reverse, lf.ebgp])
      (by rw [lf.kexp]) (by simpa [Bgp.Session.reverse] using lf.gen) hx
    have himpd := transfer (c := N.routers[l.sender]!.config) lf.ebgp lf.imp
      (fun P hP => by obtain ⟨P', hP', hacc⟩ := lf.pol; rw [hP] at hP'; cases hP'; exact hacc)
      hexpr himp
    rw [states_lt Y lf.lt] at hr
    have hrd : r.network = FatTree.dst := himpd.net ▸ hyd
    have hgr := (hY ⟨l.sender, lf.lt⟩).2.1 r hr hrd
    obtain ⟨ya, hya, hpath, _, _, _, _⟩ := himpd.bgp
    have hyp : y.asPath = #[AsSet.single (asOf N l.sender)] ++ r.asPath := by
      rw [asPath_of hya, hpath, lf.ras]
    have hu : D C (asOf N l.sender) ≤ r.asPath.size := hgr.2.2.2
    have good : GoodAt C N v y := by
      refine ⟨?_, himpd.comm hgr.2.1, ?_, ?_⟩
      · simp [Route.isBgpRoute, hya, himpd.gen, isBgp_gen hgr.1]
      · rw [hyp]; exact pathOk_cons hgr.2.2.1 hu
      · rw [hyp]
        have := lf.dist
        rw [lf.las, lf.ras] at this
        simp; omega
    refine ⟨good, fun hv => ?_, fun _ => ⟨l, hl, lf.lt, r, hr, hrd, himpd⟩⟩
    -- at the origin nothing is learned: the path ends with the origin's AS
    exfalso
    have hne : asOf N l.sender ≠ C.a0 := by
      have := lf.asne; rw [lf.las, lf.ras, show (v : Nat) = C.e0 from hv, ← hc.a0] at this
      exact fun h => this h.symm
    have hD : 1 ≤ D C (asOf N l.sender) := by
      rcases Nat.eq_zero_or_pos (D C (asOf N l.sender)) with h0 | h0
      · exact absurd (D_zero h0) hne
      · exact h0
    have hsz : 1 ≤ r.asPath.size := by omega
    have hlast := hgr.2.2.1
    have hj : r.asPath.size - 1 < r.asPath.size := by omega
    have hseg := hlast.1 _ (Array.getElem_mem hj)
    obtain ⟨a, ha⟩ : ∃ a, a ∈ (r.asPath[r.asPath.size - 1]'hj).asns := by
      have := hseg.2
      exact ⟨_, Array.getElem_mem (show 0 < _ by omega)⟩
    have hDa := hlast.2 _ hj a ha
    have hDa0 : D C a = 0 := by omega
    have ha0 := D_zero hDa0
    have hloop := himpd.noLoop
    rw [lf.las, show (v : Nat) = C.e0 from hv, ← hc.a0, ← ha0] at hloop
    have : Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ r.asPath) a = true :=
      containsAs_iff.mpr ⟨_, Array.mem_append_right _ (Array.getElem_mem hj), ha⟩
    rw [this] at hloop; cases hloop
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hf.aggs] at ha; simp at ha

end FatTreeRF
