import experiments.fattree.runs.trial.Facts

/-!
# The invariant on routes for `p`, kept by every update
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree LeanBatfish.Reasoning

/-- What router `i` holds of `p`: its routes are usable for forwarding; its BGP routes for `p`
are routes of its tier; its main-RIB routes for `p` are its BGP best paths. -/
def Inv (S : List Nat) (p : Prefix) (i : Nat) (x : RouterState) : Prop :=
  AllFwd x ∧ (∀ y ∈ x.bgp ++ x.bgpBest, y.network = p → RG (maskOf S) (roleOf i) y) ∧
  (∀ y ∈ x.main, y.network = p → y ∈ x.bgpBest)

theorem inv_empty (S : List Nat) (p : Prefix) (i : Nat) : Inv S p i {} := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy; simp [RouterState.routes] at hy
  · intro y hy; simp at hy
  · intro y hy; simp at hy

theorem routers_get? (k : Nat) (hk : k < N.size) : N.routers[k]? = some N.routers[k] := by
  simp [hk]

theorem shape (i : Fin N.size) :
    useOutputAttributesFor N.routers[i].config = false ∧ N.routers[i].announcements = #[] ∧
    N.routers[i].conditionalStatics = #[] ∧ N.routers[i].vrf.generatedRoutes = #[] ∧
    N.routers[i].ospf = none ∧ N.routers[i].isis = none ∧
    (∃ bp, N.routers[i].bgp = some bp ∧ bp.aggregates = #[] ∧ (Bgp.ribSettings bp).multipath = false) ∧
    (∀ b ∈ N.routers[i].base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true) ∧
    N.routers[i].config.exportBgpFromBgpRib = true ∧
    (∀ l, N.routers[i].config.routeFilterLists.find? "FABRIC" = some l → fabricList l = true) := by
  have h := shape_ok i
  simp only [routerShape, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Array.all_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, ?_⟩
  · revert h7; cases N.routers[i].bgp with
    | none => simp
    | some bp => intro h7; simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h7
                 exact ⟨bp, rfl, h7.1, h7.2⟩
  · intro l hl; rw [hl] at h10; exact h10

theorem link_shape {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) :
    l.sender < N.size ∧ l.session.reverse.localEnd.af.capabilities.sendCommunity = true ∧
    l.session.reverse.isEbgp = true ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always ∧ l.session.isEbgp = true := by
  have h := Array.all_eq_true'.mp (links_ok i) l hl
  simp only [linkShape, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.isEmpty_iff,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨by rw [size_eq]; exact h1, h2, h3, h4, h5, h6, h7⟩


/-- Every candidate for `p` of the BGP RIB is a route of the router's tier. -/
theorem cand_rg {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix} (hp : External p) (i : Fin N.size) (X : Nat → RouterState)
    (hX : ∀ k, k < N.size → Inv S p k (X k)) (input : Input) (hadm : Announced N p S [] i input)
    {bp : BgpProcess} (hbp : N.routers[i].bgp = some bp) {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers bp X (X i) (Rib.ofRoutes (X i).main) input = .ok cands) :
    ∀ y ∈ cands, y.network = p → RG (maskOf S) (roleOf i) y := by
  obtain ⟨hj, hann, _, _, _, _, ⟨bp', hbp', hagg, _⟩, _, _, hfab⟩ := shape i
  rw [hbp] at hbp'; cases hbp'
  intro y hy hyp
  rcases bgpCandidates_from hc hy with ⟨pol, mech, x, hx, hr⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
    ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
  · -- redistributed: only non-BGP main routes are, and those are not for `p`
    have hxp : x.network = p := by rw [← redistribute_network hr]; exact hyp
    have hxb := (hX i i.isLt).2.2 x hx hxp
    have hrg := (hX i i.isLt).2.1 x (Array.mem_append.mpr (Or.inr hxb)) hxp
    rw [redistribute_bgpRoute hrg.bgp] at hr; cases hr
  · rw [hann] at ha; simp at ha
  · -- received from a neighbor
    obtain ⟨hsl, hsc, he, hadd, hgen, _, _⟩ := link_shape hl
    have hk' : k = N.routers[l.sender] := by
      rw [routers_get? _ hsl] at hk; exact (Option.some.inj hk).symm
    subst hk'
    have hxp : x.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    have hInvk := hX l.sender hsl
    obtain ⟨x', hx', hin, hor⟩ := exports_inBlock (block := fun n => n == p)
      (U := (X l.sender).bgpBest ++ (X l.sender).main) hxs
      (fun z hz _ => Array.mem_append.mpr (Or.inl hz)) (fun z hz _ => Array.mem_append.mpr (Or.inr hz))
      hadd (by rw [hgen]; simp) hx (by simpa using hxp)
    have hx'p : x'.network = p := by simpa [InBlock] using hin
    have hx'b : x' ∈ (X l.sender).bgpBest := by
      rcases Array.mem_append.mp hx' with h | h
      · exact h
      · exact hInvk.2.2 x' h hx'p
    have hrg := hInvk.2.1 x' (Array.mem_append.mpr (Or.inr hx'b)) hx'p
    rcases hor with hexp | ⟨hnb, _⟩
    · have hchk := Array.all_eq_true'.mp (sess_ok (maskOf S) hms i) l hl
      exact sess_safe (routers_get? _ hsl) (routers_get? _ i.isLt) hchk
        (shape ⟨l.sender, hsl⟩).1 hj hsc he hrg hexp himp
    · rw [hrg.bgp] at hnb; cases hnb
  · -- from the WAN
    have hmem : e ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some he
    have hne : N.routers[i].externalPeers.isEmpty = false := by
      cases h : N.routers[i].externalPeers.isEmpty
      · rfl
      · simp only [Array.isEmpty_iff] at h
        exfalso
        have hm2 : e ∈ N.routers[i].externalPeers := hmem
        rw [h] at hm2; simp at hm2
    have hrole := external_cores i hne
    rw [hrole]
    obtain ⟨net, asPath, comms, med, origin, hann⟩ := hadm.1 a ha
    have hap : a.2.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    have hord := hadm.2.1 a ha hap
    have hchk := Array.all_eq_true'.mp (wan_ok (maskOf S) hms i) e hmem
    exact wan_safe (routers_get? _ i.isLt) hchk hfab hj hp hap hord (by rw [hann]; rfl) (by rw [hann]; rfl) himp
  · obtain ⟨g, hg, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at hg; simp at hg


theorem states_eq (Y : Fin N.size → RouterState) (k : Nat) (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem states_inv {S : List Nat} {p : Prefix} {Y : Fin N.size → RouterState}
    (hY : ∀ k : Fin N.size, Inv S p k (Y k)) : ∀ k, k < N.size → Inv S p k (N.states Y k) := by
  intro k hk; rw [states_eq Y k hk]; exact hY ⟨k, hk⟩

theorem announced_nh {p : Prefix} {S : List Nat} {i : Fin N.size} {x : Input}
    (hadm : Announced N p S [] i x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hadm.1 a ha
  rw [h]; rfl

/-- One update keeps the invariant. -/
theorem step_inv {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix} (hp : External p)
    (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hadm : Announced N p S [] i x)
    (hY : ∀ k : Fin N.size, Inv S p k (Y k)) {st : RouterState}
    (hstep : N.routers[i].step N.routers (N.states Y) x = .ok st) : Inv S p i st := by
  have hX := states_inv hY
  obtain ⟨hj, hann, hcs, hgr, hospf, hisis, ⟨bp, hbp, hagg, hmp⟩, hbase, _, _⟩ := shape i
  obtain ⟨ospfRes, isisRes, stat, gens, hospfS, hisisS, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hstep
  rw [index_eq] at hospfS hisisS hbgp hstat hgens
  have hgr' : N.routers[(i : Nat)].vrf.generatedRoutes = #[] := hgr
  have hospf' : N.routers[(i : Nat)].ospf = none := hospf
  have hisis' : N.routers[(i : Nat)].isis = none := hisis
  have hcs' : N.routers[(i : Nat)].conditionalStatics = #[] := hcs
  refine ⟨?_, ?_, ?_⟩
  · refine step_fwd hstep (fwd_ok i) (fun k => ?_) (fun a ha => ?_)
    · by_cases hk : k < N.size
      · exact (hX k hk).1
      · simp only [Network.states, hk, dite_false]; intro y hy; simp [RouterState.routes] at hy
    · obtain ⟨_, _, _, _, _, h⟩ := hadm.1 a ha
      rw [h]; rfl
  · obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hbp hbgp
    intro y hy hyp
    have hyc : y ∈ cands := by
      apply mem_selectBgp (st := Bgp.ribSettings bp) (main := Rib.ofRoutes (N.states Y i).main)
        (old := (N.states Y i).bgp)
      rw [← hres]
      exact Array.mem_append.mp hy
    exact cand_rg hms hp i _ hX x hadm hbp hc y hyc hyp
  · intro y hy hyp
    rw [hmain] at hy
    have hy := mem_mainRib hy
    simp only [Array.mem_append] at hy
    rcases hy with ((((hb | hs) | hg) | ho) | hi) | he
    · obtain ⟨q, hq, hc⟩ := hbase y hb
      rw [hyp, hp q hq] at hc; cases hc
    · unfold Router.activeStatics at hstat
      rw [hcs] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      subst hstat; simp at hs
    · unfold Router.generated at hgens
      simp [hgr', pure, Except.pure] at hgens
      subst hgens; simp at hg
    · unfold Router.ospfStep at hospfS
      simp [hospf', pure, Except.pure] at hospfS
      subst hospfS; simp at ho
    · unfold Router.isisStep at hisisS
      simp [hisis', pure, Except.pure] at hisisS
      subst hisisS; simp at hi
    · rw [hbp] at he
      have he := (Array.mem_filter.mp he).1
      simpa [exposed, hmp] using he

/-- **The invariant is kept by every update.** -/
theorem update_inv {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix} (hp : External p)
    (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hadm : Announced N p S [] i x)
    (hY : ∀ k : Fin N.size, Inv S p k (Y k)) : Inv S p i (N.system.update i Y x) := by
  obtain ⟨st, hstep, hupd⟩ := LeanBatfish.NF2.Model.update_ok N stepCheck_ok i Y x (announced_nh hadm)
  rw [hupd]
  exact step_inv hms hp i Y x hadm hY hstep

end FatTreeProof

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-- What a route of any tier says of the requirement. -/
theorem rg_requirement {S : List Nat} (hms : maskOf S ∈ masks) {role : Nat} (hrole : role ∈ [0, 1, 2])
    {r : Route} (h : RG (maskOf S) role r) :
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r := by
  obtain ⟨hext, hten⟩ := Kc_find _ hms role hrole
  refine ⟨h.comms _ _ hext, fun t h1 h8 => ?_⟩
  have := h.comms _ _ (hten (t - 1) (by simp; omega))
  rw [show t - 1 + 1 = t by omega, getD_maskOf S _ (by omega), show t - 1 + 1 = t by omega] at this
  show r.communities.contains (tenantTag t) = true ↔ t ∈ S
  rw [this]; simp

end FatTreeProof
