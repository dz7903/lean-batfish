import experiments.fattree.runs.trial.Safety

/-!
# Liveness of one update

`Ready`: the main RIB resolves the next hops the router needs (true after any update).
`update_has_core`: a core whose old state is ready selects a route for `p` from the WAN.
`update_has_link`: a router whose old state is ready and that reads a neighbor holding a route
for `p` over a link the route crosses selects a route for `p`.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Reasoning

variable {N : Network} {S : List Nat} {p : Prefix}

/-- The main RIB of `x` resolves the next hops that `r`'s base routes cover. -/
def Ready (r : Router) (x : RouterState) : Prop :=
  ∀ nh, resolvesB r nh = true → Bgp.resolvable (Rib.ofRoutes x.main) nh = true

/-- The router holds a best path for `p`. -/
def HasP (p : Prefix) (x : RouterState) : Prop := ∃ y ∈ x.bgpBest, y.network = p

/-- A router sends, over a session that advertises inactive routes, the export of each best
path (`exports_mem` without the main-RIB condition). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {bp : BgpProcess} (hp : k.bgp = some bp)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem update_ready (h : Hyp N S p) (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S [] i x) (hY : ∀ k : Fin N.size, Inv N S p k (Y k)) :
    Ready N.routers[i] (N.system.update i Y x) := by
  have hinv := inv_update h i Y x hx hY
  obtain ⟨st, hst, hup⟩ := AclOk.Model.update_ok N h.step i Y x (announced_nh hx)
  rw [hup] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro nh hres
  unfold resolvesB at hres
  rw [Array.any_eq_true] at hres
  obtain ⟨j, hj, hb⟩ := hres
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hnr, hnet⟩ := hb
  have hbm : N.routers[i].base[j] ∈ N.routers[i].base := Array.getElem_mem hj
  have hfwd := hinv.2.2.2
  have key : ∀ L : Array Route, N.routers[i].base[j] ∈ L →
      (∀ y ∈ mainRib L, y.nonForwarding = false) →
      Bgp.resolvable (Rib.ofRoutes (mainRib L)) nh = true := by
    intro L hL hF
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨_, hL, rfl, hnr⟩
    exact resolvable_mainRib hy (hF y hy) (len := N.routers[i].base[j].network.len.val)
      (Fin.isLt _) (by rw [hyn]; exact hnet.symm)
  rw [hmain]
  apply key
  · simp [hbm]
  · intro y hy
    apply hfwd
    have hy' : y ∈ st.main := by rw [hmain]; exact hy
    simp [RouterState.routes, hy']


theorem states_self (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  simp [Network.states]

/-- Candidates for `p` give a best path for `p`. -/
theorem has_of_cand {i : Fin N.size} {Y : Fin N.size → RouterState} {x : Input} {st : RouterState}
    {bp : BgpProcess} (hbp : N.routers[i].bgp = some bp)
    (hbgp : N.routers[i].bgpStep N.routers (N.states Y) (N.states Y N.routers[i].index)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) x = .ok (st.bgp, st.bgpBest))
    (hc : ∀ cands, N.routers[i].bgpCandidates N.routers bp (N.states Y)
      (N.states Y N.routers[i].index) (Rib.ofRoutes (N.states Y N.routers[i].index).main) x =
        .ok cands → ∃ y ∈ cands, y.network = p) : HasP p st := by
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyp⟩ := hc cands hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy
  have : st.bgpBest = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
  exact ⟨b, this ▸ hb, hbn.trans hyp⟩

theorem update_has_link (h : Hyp N S p) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Announced N p S [] i x) (hY : ∀ k : Fin N.size, Inv N S p k (Y k))
    (hready : Ready N.routers[i] (Y i)) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hcr : crosses N S i l = true) {k : Router} (hk : N.routers[l.sender]? = some k)
    (hhas : HasP p (N.states Y l.sender)) : HasP p (N.system.update i Y x) := by
  obtain ⟨st, hst, hup⟩ := AclOk.Model.update_ok N h.step i Y x (announced_nh hx)
  rw [hup]
  obtain ⟨_, hidx, _, hfmt, ⟨bp, hbp, _⟩, _, _, _, _, _, hlinks, _⟩ := rc_parts (rc h i)
  obtain ⟨_, _, _, hfk, ⟨bpk, hbpk, _⟩, _⟩ := rc_parts (rc' h hk)
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  apply has_of_cand hbp hbgp
  intro cands hcands
  obtain ⟨y0, hy0, hy0p⟩ := hhas
  have hcls0 := (states_inv hY l.sender).2.1 y0 hy0 hy0p
  have hlc := hlinks l hl
  obtain ⟨a, pres, hout, o1, hexp, _, htrue⟩ :=
    link_compute (r := N.routers[i]) h.hS h.hp (by simp) hlc hk hfk hfmt hy0p hcls0
  have ha : a = true := by
    unfold crosses at hcr; rw [hout] at hcr; cases a <;> simp_all
  obtain ⟨e, y, he, himp, hyn, _, hnh, _, hres⟩ := htrue ha
  subst he
  have hlc' := hlc
  unfold linkCheck at hlc'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlc'
  obtain ⟨⟨⟨⟨⟨⟨_, hadd⟩, hadv⟩, _⟩, _⟩, _⟩, _⟩ := hlc'
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hexs := exports_mem' hxs hbpk hadd hadv hy0 hexp
  have hresolved : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) y = true := by
    unfold resolvedIn
    rw [hnh]
    simp only [Bool.or_eq_true]
    right
    rw [hidx, states_self]
    exact hready _ hres
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs e hexs y himp hresolved
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, hyn]


theorem tierOf_eq (i : Fin N.size) : tierOf N i = (tier (hostOf N i)).getD 3 := by
  unfold tierOf hostOf
  rw [Array.getElem?_eq_getElem i.isLt]
  rfl

theorem isCore_of {i : Fin N.size} (ht : tierOf N i = 2) : IsCore N i := by
  rw [tierOf_eq] at ht
  unfold IsCore
  cases h : tier (hostOf N i) <;> simp_all

theorem tier_of_isEdge {i : Fin N.size} (he : IsEdge N i) : tierOf N i = 0 := by
  rw [tierOf_eq]
  unfold IsEdge at he
  simp [he]

theorem update_has_core (h : Hyp N S p) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Announced N p S [] i x) (hready : Ready N.routers[i] (Y i))
    (ht : tierOf N i = 2) : HasP p (N.system.update i Y x) := by
  obtain ⟨st, hst, hup⟩ := AclOk.Model.update_ok N h.step i Y x (announced_nh hx)
  rw [hup]
  obtain ⟨_, hidx, _, hfmt, ⟨bp, hbp, _⟩, _, _, _, _, _, _, hwan, _⟩ := rc_parts (rc h i)
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  apply has_of_cand hbp hbgp
  intro cands hcands
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 (isCore_of ht) (by simp)
  cases hf : N.routers[i].externalPeers.find? (·.1 == a.1) with
  | none =>
    exfalso
    have := Array.find?_eq_none.mp hf e he
    simp [hea] at this
  | some e' =>
    have he'mem := Array.mem_of_find?_eq_some hf
    have he'a : e'.1 = a.1 := by simpa using Array.find?_some hf
    have hw := hwan ht e' he'mem
    obtain ⟨net, asp, cs, med, o, ha2⟩ := hx.1 a ha
    have hnet : net = p := by rw [← hap, ha2]; rfl
    subst hnet
    have hin := hx.2.1 a ha hap
    rw [ha2] at hin
    obtain ⟨z, himp, hzn, _, hznh, _⟩ := wan_compute h.hS h.hp hfmt hw hin
    rw [← ha2] at himp
    have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
      unfold resolvedIn
      rw [hznh]
      simp only [Bool.or_eq_true]
      right
      rw [hidx, states_self]
      apply hready
      unfold wanCheck at hw
      simp only [Bool.and_eq_true] at hw
      rw [← he'a]; exact hw.1.1
    obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcands).1 a ha e' hf z himp hres
    refine ⟨y', hy', ?_⟩
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, hzn]

end FatTreeProof
