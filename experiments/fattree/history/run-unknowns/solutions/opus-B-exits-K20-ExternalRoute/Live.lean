import experiments.fattree.runs.trial.Update

/-!
# What one update reaches

The converged predicates: a router's next hops resolve in its main RIB (`Qc`), and it selects a
route for the prefix (`Qh`). Every update reaches `Qc` (`conn_update`); a core whose next hops
resolve reaches `Qh` from the WAN (`core_update`); a router whose next hops resolve reaches `Qh`
over a live link from a router in `Qh` (`link_update`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model FatTree Reasoning

variable {N : Network}

/-- The next hops of router `v`'s sessions resolve in its main RIB. -/
def Qc (N : Network) (v : Nat) (st : RouterState) : Prop :=
  ∀ ip ∈ nhIps N v, Bgp.resolvable (Rib.ofRoutes st.main) ip = true

/-- The router selects a route for the prefix. -/
def Qh (p : Prefix) (st : RouterState) : Prop := ∃ r ∈ st.bgpBest, r.network = p

/-- A router sends the export of each of its best paths, over a session that advertises
inactive routes and sends no additional paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hinact : s.advertiseInactive = true) {r : Route}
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
    · simp [hinact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem input_nh {p : Prefix} {S : List Nat} {v : Fin N.size} {x : Input}
    (hadm : Announced N p S [] v x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, path, comms, med, origin, h⟩ := hadm.1 a ha
  rw [h]; rfl

/-- **Next hops resolve after any update.** -/
theorem conn_update {p : Prefix} (hp : External p) (hr : routersOk N = true) {S : List Nat}
    (hS : SFacts N S) (hc2 : N.stepCheck2 = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hadm : Announced N p S [] v x) (hY : ∀ w : Fin N.size, Inv N p S w.val (Y w)) :
    Qc N v (N.system.update v Y x) := by
  have hinv := inv_update hp hr hS v Y x hadm hY
  obtain ⟨st, hst, heq⟩ := update_ok2 N hc2 v Y x (input_nh hadm)
  rw [heq] at hinv ⊢
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hf := routerFacts_of hr v.isLt
  intro ip hip
  have hconn := hf.conn
  unfold connOk at hconn
  obtain ⟨y, hy, hyc⟩ := Array.any_eq_true'.mp (List.all_eq_true.mp hconn ip hip)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hyc
  obtain ⟨hnr, len, -, hlen⟩ := hyc
  rw [rt v] at hy
  have hfw := (AllFwd.tables hinv.1).1
  rw [hmain] at hfw ⊢
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty ⟨y, Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy)))), rfl, hnr⟩
  exact resolvable_mainRib hy' (hfw y' hy') len.isLt (by rw [hy'n, hlen])

theorem tier_of {v : Fin N.size} {t : Nat} (h : tierOf N v = t) (ht : t ≠ 3) :
    tier (hostOf N v) = some t := by
  unfold tierOf at h
  rw [rt v] at h
  unfold hostOf
  revert h
  cases tier N.routers[v].config.hostname with
  | none => intro h; exact absurd h.symm ht
  | some t' => intro h; simp only at h; rw [h]

theorem qh_of_cand {p : Prefix} {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input}
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st)
    {bp : BgpProcess} (hbp : N.routers[v].bgp = some bp)
    (hcand : ∀ cands, N.routers[v].bgpCandidates N.routers bp (N.states Y)
      (N.states Y N.routers[v].index) (Rib.ofRoutes (N.states Y N.routers[v].index).main) x =
        .ok cands → ∃ y ∈ cands, y.network = p) : Qh p st := by
  obtain ⟨-, -, -, -, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyp⟩ := hcand cands hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  rw [← heq] at hb
  exact ⟨b, hb, hbn.trans hyp⟩

theorem network_of_sourceKey {y z : Route} (h : sourceKey y = sourceKey z) :
    y.network = z.network := by
  simp only [sourceKey, Prod.mk.injEq] at h
  exact h.1

/-- **A core selects a route for the prefix from the WAN.** -/
theorem core_update {p : Prefix} (hp : External p) (hr : routersOk N = true) {S : List Nat}
    (hS : SFacts N S) (hc2 : N.stepCheck2 = true) (v : Fin N.size) (hcore : tierOf N v = 2)
    (Y : Fin N.size → RouterState) (x : Input) (hadm : Announced N p S [] v x)
    (hown : Qc N v (Y v)) : Qh p (N.system.update v Y x) := by
  have hN := netLike hp hr
  have hf := routerFacts_of hr v.isLt
  have hidx : N.routers[v].index = v.val := by rw [← rt v]; exact hf.idx
  obtain ⟨st, hst, heq⟩ := update_ok2 N hc2 v Y x (input_nh hadm)
  rw [heq]
  obtain ⟨bp, hbp, -⟩ := hf.bgp
  rw [rt v] at hbp
  refine qh_of_cand hst hbp fun cands hc => ?_
  obtain ⟨a, ha, hap, e, he, hea⟩ := hadm.2.2 (tier_of hcore (by decide)) (by simp)

  have hfind : ∃ e', N.routers[v].externalPeers.find? (·.1 == a.1) = some e' := by
    cases h : N.routers[v].externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      have := Array.find?_eq_none.mp h e he
      simp [hea] at this
  obtain ⟨e', he'⟩ := hfind
  have hem := Array.mem_of_find?_eq_some he'
  have hea' : e'.1 = a.1 := by simpa using Array.find?_some he'
  obtain ⟨net, path, comms, med, origin, ha2⟩ := hadm.1 a ha
  have hnet : net = p := by rw [ha2] at hap; exact hap
  have hin := hadm.2.1 a ha hap
  rw [ha2, ← hea'] at hin
  have hem' : (e'.1, e'.2) ∈ N.routers[v.val]!.externalPeers := by rw [rt v]; exact hem
  have hext := hf.extAll _ hem'
  obtain ⟨z, hz, hznh⟩ := wan_live hN hem' hext.1 hf.uoa hext.2 hS.wan
    (hS.wanOk v v.isLt hcore) hnet hin
  rw [rt v] at hz
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [hidx]
    unfold Network.states
    rw [dif_pos v.isLt]
    exact hown e'.1 (by
      unfold nhIps; rw [rt v]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e', Array.mem_toList_iff.mpr hem, rfl⟩))
  have hz' : Bgp.importRoute N.routers[v].config e'.2 a.2 = .ok (some z) := by rw [ha2, ← hea']; exact hz
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e' he' z hz' hres
  refine ⟨y, hy, ?_⟩
  rw [network_of_sourceKey hyk, import_network hz', hap]

/-- **Over a live link, a router selects a route for the prefix.** -/
theorem link_update {p : Prefix} (hp : External p) (hr : routersOk N = true) {S : List Nat}
    (hS : SFacts N S) (hc2 : N.stepCheck2 = true) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hlive : linkLive N S v l = true)
    (Y : Fin N.size → RouterState) (x : Input) (hadm : Announced N p S [] v x)
    (hY : ∀ w : Fin N.size, Inv N p S w.val (Y w)) (hsrc : Qh p (N.states Y l.sender))
    (hown : Qc N v (Y v)) : Qh p (N.system.update v Y x) := by
  have hN := netLike hp hr
  have hf := routerFacts_of hr v.isLt
  have hidx : N.routers[v].index = v.val := by rw [← rt v]; exact hf.idx
  have hlo := linkFacts (hf.links l (by rw [rt v]; exact hl))
  obtain ⟨st, hst, heq⟩ := update_ok2 N hc2 v Y x (input_nh hadm)
  rw [heq]
  obtain ⟨bp, hbp, -⟩ := hf.bgp
  rw [rt v] at hbp
  refine qh_of_cand hst hbp fun cands hc => ?_
  obtain ⟨r, hr', hrp⟩ := hsrc
  have hg : Good N S l.sender r := (states_inv hY l.sender).2 r (by simp [hr']) hrp
  obtain ⟨e, z, he, hz, hznh⟩ := link_live hN hlo hf.uoa hlive hg hrp
  have hk : N.routers[l.sender]? = some N.routers[l.sender]! := by
    rw [getElem!_pos N.routers l.sender hlo.lt]; simp [hlo.lt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨kbp, hkbp⟩ := Option.isSome_iff_exists.mp hlo.bgp
  have hex := exports_mem' hxs hkbp hlo.noadd hlo.inact hr' he
  rw [rt v] at hz
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [hidx]
    unfold Network.states
    rw [dif_pos v.isLt]
    exact hown _ (by
      unfold nhIps; rw [rt v]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩))
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hex z hz hres
  refine ⟨y, hy, ?_⟩
  rw [network_of_sourceKey hyk, import_network hz, export_network he, hrp]

end FatTree.Trial
