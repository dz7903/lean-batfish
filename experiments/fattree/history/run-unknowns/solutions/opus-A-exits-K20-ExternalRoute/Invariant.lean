import experiments.fattree.runs.trial.NetChecks
import experiments.fattree.spec.Properties.External

/-!
# The invariant: every route for the prefix is good
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option maxHeartbeats 2000000

/-! ## Reading the checks -/

section
variable {N : Network}

theorem getElem!_fin (i : Fin N.size) : N.routers[i.val]! = N.routers[i] := by
  simp [getElem!_pos, i.isLt]

theorem routerOk_of (hN : netCheck N = true) (i : Fin N.size) : routerOk N i N.routers[i] = true := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hN
  have := hN.1 i.val i.isLt
  rwa [getElem!_fin] at this

theorem invOk_of (hN : netCheck N = true) {S : List Nat} (hS : S ∈ masks) (i : Fin N.size) :
    invOk N S N.routers[i] = true := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hN
  have := (hN.2 S hS i.val i.isLt).1
  rwa [getElem!_fin] at this

theorem edgeOk_of (hN : netCheck N = true) {S : List Nat} (hS : S ∈ masks) (i : Fin N.size)
    (he : tierOf N.routers[i] = 0) : edgeOk N S N.routers[i] = true := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hN
  have := (hN.2 S hS i.val i.isLt).2
  rw [getElem!_fin, he] at this
  simpa using this

/-- What `routerOk` says. -/
structure RouterFacts (N : Network) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ann : r.announcements = #[]
  proc : procOk r = true
  base : ∀ b ∈ r.base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  uo : useOutputAttributesFor r.config = false
  tier : tierOf r ≤ 2
  links : ∀ l ∈ r.bgpLinks, linkOk N r l = true
  ext : r.externalPeers = #[] ∨ (tierOf r = 2 ∧ ∀ e ∈ r.externalPeers, extOk r e = true)

theorem routerFacts {i : Nat} {r : Router} (h : routerOk N i r = true) : RouterFacts N i r := by
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Array.all_eq_true', List.any_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by
    rcases h12 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩⟩

end

/-! ## The invariant -/

def InvR (τ : Nat) (S : List Nat) (p : Prefix) (x : RouterState) : Prop :=
  ∀ r, (r ∈ x.bgp ∨ r ∈ x.bgpBest ∨ r ∈ x.main) → r.network = p → Good τ S r

theorem invR_empty (τ : Nat) (S : List Nat) (p : Prefix) : InvR τ S p {} := by
  intro r hr; simp at hr

theorem linkCheck_congr {k i : Router} {s : Bgp.Session} {S S' : List Nat}
    (h : tenants S = tenants S') (b : Bool) : linkCheck k i s S b = linkCheck k i s S' b := by
  simp only [linkCheck, importCheck, tracked, h]

theorem wanCheck_congr {c : Configuration} {s : Bgp.Session} {S S' : List Nat}
    (h : tenants S = tenants S') (b : Bool) : wanCheck c s S b = wanCheck c s S' b := by
  simp only [wanCheck, importCheck, tracked, trackedWan, h]

theorem fabric_ne {p : Prefix} (hp : External p) {n : Prefix}
    (h : ∃ q ∈ fabricBlocks, q.containsPrefix n = true) : n ≠ p := by
  rintro rfl
  obtain ⟨q, hq, h⟩ := h
  rw [hp q hq] at h; cases h

theorem good_isBgp {τ : Nat} {S : List Nat} {r : Route} (h : Good τ S r) : r.isBgpRoute = true := by
  simp [Route.isBgpRoute, h.bs, h.gen]

theorem states_eq {N : Network} (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by simp [Network.states, hk]

theorem procOk_some {r : Router} (h : procOk r = true) :
    ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false := by
  unfold procOk at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h
    exact ⟨p, hp, h.1, h.2⟩
  · cases h

/-- **An update keeps the invariant.** -/
theorem step_inv {N : Network} (hN : netCheck N = true) {S S' : List Nat} (hS' : S' ∈ masks)
    (hSS : tenants S = tenants S') {p : Prefix} (hp : External p) (i : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : Announced N p S [] i x)
    (hY : ∀ j : Fin N.size, InvR (tierOf N.routers[j]) S p (Y j)) :
    InvR (tierOf N.routers[i]) S p (N.system.update i Y x) := by
  have hF := routerFacts (routerOk_of hN i)
  have hI := invOk_of hN hS' i
  simp only [invOk, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true'] at hI
  have hYs : ∀ k (hk : k < N.size), InvR (tierOf N.routers[k]) S p (N.states Y k) := by
    intro k hk; rw [states_eq Y hk]; exact hY ⟨k, hk⟩
  obtain ⟨p0, hp0, hagg, hmp⟩ := procOk_some hF.proc
  show InvR _ S p (N.routers[i].update N.routers (N.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
      step_parts hst
    obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp0 hbgp
    have hold : N.states Y N.routers[i].index = Y i := by
      rw [hF.index, states_eq Y i.isLt]
    -- every candidate for the prefix is good
    have hcand : ∀ y ∈ cands, y.network = p → Good (tierOf N.routers[i]) S y := by
      intro y hy hyp
      rcases bgpCandidates_from hcands hy with
        ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x1, hx1, himp⟩ |
        ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
      · exfalso
        by_cases hb : x0.isBgpRoute = true
        · rw [redistribute_bgpRoute hb] at hred; cases hred
        · have hnet := redistribute_network hred
          rw [hold] at hx0
          exact hb (good_isBgp (hY i x0 (Or.inr (Or.inr hx0)) (hnet ▸ hyp)))
      · rw [hF.ann] at ha; simp at ha
      · have hlk := hF.links l hl
        simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Array.isEmpty_iff] at hlk
        obtain ⟨⟨⟨hlt, hfacts⟩, hadd⟩, hgen⟩ := hlk
        have hkk : k = N.routers[l.sender]! := by
          rw [getElem!_pos N.routers l.sender hlt]
          rw [Array.getElem?_eq_getElem hlt] at hk
          exact (Option.some.inj hk).symm
        subst hkk
        have hx1p : x1.network = p := by rw [← (importRoute_network himp).1]; exact hyp
        obtain ⟨x0, hx0U, hx0in, hexp⟩ := exports_inBlock (block := fun q => q == p)
          (U := (N.states Y l.sender).bgpBest ++ (N.states Y l.sender).main) hxs
          (fun y hy _ => Array.mem_append_left _ hy) (fun y hy _ => Array.mem_append_right _ hy)
          hadd (by rw [hgen]; intro g hg; simp at hg) hx1 (by simp [InBlock, hx1p])
        have hx0p : x0.network = p := by simpa [InBlock] using hx0in
        have hgood0 : Good (tierOf N.routers[l.sender]!) S x0 := by
          have := hYs l.sender hlt x0 (by
            rcases Array.mem_append.1 hx0U with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)) hx0p
          rwa [getElem!_pos N.routers l.sender hlt]
        rcases hexp with hexp | ⟨hnb, _⟩
        · have hlc := hI.1 l hl
          rw [← linkCheck_congr hSS] at hlc
          exact link_good hlc hfacts hgood0 hexp himp
        · rw [good_isBgp hgood0] at hnb; cases hnb
      · have he' : e ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some he
        rcases hF.ext with hnil | ⟨htier, hext⟩
        · rw [hnil] at he'; simp at he'
        · have hep := hext e he'
          simp only [extOk, Bool.and_eq_true, Bool.not_eq_true'] at hep
          have hnet : a.2.network = p := by rw [← (importRoute_network himp).1]; exact hyp
          have hwan := hI.2 e he'
          rw [← wanCheck_congr hSS] at hwan
          rw [htier]
          exact wan_good hwan hep.1.1 hF.uo hp (hx.1 a ha) hnet (hx.2.1 a ha hnet) himp
      · exfalso
        obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
        rw [hagg] at ha; simp at ha
    have hsel1 : st.bgp = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (N.states Y N.routers[i].index).bgp cands).1 := by rw [← hsel]
    have hsel2 : st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
    have hbest : ∀ r ∈ st.bgpBest, r.network = p → Good (tierOf N.routers[i]) S r := by
      intro r hr hrp
      rw [hsel2] at hr
      exact hcand r (mem_selectBgp (Or.inr hr)) hrp
    intro r hr hrp
    rcases hr with hr | hr | hr
    · rw [hsel1] at hr
      exact hcand r (mem_selectBgp (Or.inl hr)) hrp
    · exact hbest r hr hrp
    · rw [hmain] at hr
      have hr := mem_mainRib hr
      have hstat' : stat = #[] := by
        unfold Router.activeStatics at hstat
        rw [hF.statics] at hstat
        simpa [Router.collect, pure, Except.pure] using hstat.symm
      have hgens' : gens = #[] := by
        unfold Router.generated at hgens
        rw [hF.gens] at hgens
        simpa [pure, Except.pure] using hgens.symm
      have hospf' : ospfRes.2.2.2.2 = #[] := by
        unfold Router.ospfStep at hospf
        rw [hF.ospf] at hospf
        simp only [pure, Except.pure, Except.ok.injEq] at hospf
        rw [← hospf]
      have hisis' : isisRes.2.2 = #[] := by
        unfold Router.isisStep at hisis
        rw [hF.isis] at hisis
        simp only [pure, Except.pure, Except.ok.injEq] at hisis
        rw [← hisis]
      rw [hstat', hgens', hospf', hisis', hp0] at hr
      simp only [Array.append_empty, Array.mem_append] at hr
      rcases hr with hr | hr
      · exact absurd hrp (fabric_ne hp (hF.base r hr))
      · have hr := (Array.mem_filter.1 hr).1
        simp only [exposed, hmp, Bool.not_false, if_true] at hr
        exact hbest r hr hrp
  · rw [hF.index, states_eq Y i.isLt]
    exact hY i

end FatTree.Proof
