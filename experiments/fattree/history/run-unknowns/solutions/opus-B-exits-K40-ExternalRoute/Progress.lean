import experiments.fattree.runs.trial.Step

/-!
# The CB-roots and CB-edges

Given that an update succeeds: every router's main RIB resolves its peers (`conn_update`); a
core that the WAN announces the prefix to selects a route for it (`root_update`); a router
that reads a route for the prefix from a neighbor over an open session selects one
(`edge_update`).
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- After a successful update, the main RIB resolves the peers' addresses. -/
theorem conn_update {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hok : ∀ v, routerOk N S v = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S [] v x)
    (hY : ∀ w, Inv N p S w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    Q N p v .conn (N.system.update v Y x) := by
  obtain ⟨hupd, bp, hbp, cands, hc, hsel, hmain⟩ := update_parts hnet v Y x hst
  have hinv := inv_update hnet hp hok v Y x hx hY
  rw [hupd] at hinv ⊢
  have hr := netOk_facts hnet v
  have key : ∀ ip, (∃ b ∈ N.routers[v].base, b.nonRouting = false ∧
      Prefix.make ip b.network.len = b.network) → Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
    intro ip ⟨b, hb, hnr, hmk⟩
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[v].base ++ st.bgpBest.filter (!·.nonRouting))
      ⟨b, Array.mem_append_left _ hb, rfl, hnr⟩
    have hyf : y.nonForwarding = false := (AllFwd.tables hinv.fwd).1 y (by rw [hmain]; exact hy)
    rw [hmain]
    exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn, ← hmk]; rfl)
  refine ⟨fun l hl => key _ (hr.links l hl).2.2.2, fun e he => key _ (hr.ext e he)⟩

/-- From a candidate for the prefix, the router selects a route for it, active in its main
RIB. -/
theorem route_of_cand {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hok : ∀ v, routerOk N S v = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S [] v x)
    (hY : ∀ w, Inv N p S w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) {bp : BgpProcess}
    (hbp : N.routers[v].bgp = some bp) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers bp (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
      .ok cands)
    {y : Route} (hy : y ∈ cands) (hyp : y.network = p) :
    Q N p v .route (N.system.update v Y x) := by
  obtain ⟨hupd, bp', hbp', cands', hc', hsel, hmain⟩ := update_parts hnet v Y x hst
  rw [hbp] at hbp'; cases hbp'
  rw [hc] at hc'; cases hc'
  have hinv := inv_update hnet hp hok v Y x hx hY
  rw [hupd] at hinv ⊢
  have hr := netOk_facts hnet v
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have : st.bgpBest = (selectBgp _ _ _ cands).2 := congrArg Prod.snd hsel
    rw [this]; exact hb
  have hbg := hinv.best b hb' (by rw [hbn, hyp])
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := N.routers[v].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbg.nonRouting]⟩),
      rfl, hbg.nonRouting⟩
  refine ⟨m, ?_, by rw [hmn, hbn, hyp], by rw [hmain]; exact isActive_mainRib hm⟩
  rcases Array.mem_append.mp (mem_mainRib hm) with hmb | hmb
  · exfalso
    obtain ⟨q, hq, hqc⟩ := hr.base m hmb
    have := hp q hq
    rw [hmn, hbn, hyp] at hqc
    rw [hqc] at this; cases this
  · exact (Array.mem_filter.mp hmb).1

theorem tier_core {N : Network} {v : Fin N.size} (h : tierN N v = 2) : IsCore N v := by
  unfold tierN at h
  unfold IsCore
  cases ht : tier (hostOf N v) with
  | none => rw [ht] at h; simp at h
  | some t => rw [ht] at h; simp at h; rw [h]

/-- **A CB-root**: a core selects a route for the prefix the WAN announces, once its main RIB
resolves its peers. -/
theorem root_update {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hok : ∀ v, routerOk N S v = true) (v : Fin N.size) (hv : tierN N v = 2)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S [] v x)
    (hY : ∀ w, Inv N p S w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) (hconn : Q N p v .conn (Y v)) :
    Q N p v .route (N.system.update v Y x) := by
  obtain ⟨hupd, bp, hbp, cands, hc, hsel, hmain⟩ := update_parts hnet v Y x hst
  have hr := netOk_facts hnet v
  obtain ⟨-, hwan, -⟩ := routerOk_facts (hok v)
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 (tier_core hv) (by simp)
  -- the first WAN session of the announcing peer
  have hfind : ∃ e', N.routers[v].externalPeers.find? (·.1 == a.1) = some e' := by
    cases hf : N.routers[v].externalPeers.find? (·.1 == a.1) with
    | none =>
      have := Array.find?_eq_none.mp hf e he
      simp [hea] at this
    | some e' => exact ⟨e', rfl⟩
  obtain ⟨e', hf⟩ := hfind
  have he' := Array.mem_of_find?_eq_some hf
  have hea' : e'.1 = a.1 := by simpa using Array.find?_some hf
  have hne : N.routers[v].externalPeers ≠ #[] := by intro h; rw [h] at he; simp at he
  have hshape := input_shape hx ha
  obtain ⟨z, hz, hzp, hzn⟩ := wan_open (hwan e' he') (hr.fabric hne) hr.use hp
    (hx.2.1 a ha hap) hap hshape.2.2.2.2 hshape.1
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hzn]; simp only
    rw [← hea', hconn.2 e' he', Bool.or_true]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e' hf z hz hres
  have hyp : y.network = p := by
    have := congrArg Prod.fst hyk; simp only [sourceKey] at this; rw [this, hzp]
  exact route_of_cand hnet hp hok v Y x hx hY hst hbp hc hy hyp


/-- **A CB-edge**: over a session that `linkOpen` opens, a router whose main RIB resolves its
peers selects a route for the prefix once the sender selects one. -/
theorem edge_update {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hok : ∀ v, routerOk N S v = true) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender < N.size) (hopen : linkOpen N S v l = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S [] v x)
    (hY : ∀ w, Inv N p S w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) (hconn : Q N p v .conn (Y v))
    (hprem : Q N p ⟨l.sender, hs⟩ .route (Y ⟨l.sender, hs⟩)) :
    Q N p v .route (N.system.update v Y x) := by
  obtain ⟨hupd, bp, hbp, cands, hc, -, -⟩ := update_parts hnet v Y x hst
  have hf := netOk_facts hnet
  have hr := hf v
  obtain ⟨hsafe, -, -⟩ := routerOk_facts (hok v)
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [states_lt Y hs] at hxs'
  obtain ⟨r, hrb, hrp, hact⟩ := hprem
  have hg := (hY _).best r hrb hrp
  obtain ⟨y, z, hy, hz, hzp, hzn⟩ :=
    link_open hopen (hsafe l hl) hs (by exact (hf ⟨l.sender, hs⟩).use) hr.use hg
  obtain ⟨kp, hkp, -, -⟩ := (hf ⟨l.sender, hs⟩).bgp
  obtain ⟨-, hadd, -, -⟩ := hr.links l hl
  have he : y ∈ xs := exports_mem hxs' hkp hadd hrb hact hy
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hzn]; simp only
    rw [hconn.1 l hl, Bool.or_true]
  obtain ⟨y', hy', hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs y he z hz hres
  have hyp : y'.network = p := by
    have := congrArg Prod.fst hyk; simp only [sourceKey] at this; rw [this, hzp, hrp]
  exact route_of_cand hnet hp hok v Y x hx hY hst hbp hc hy' hyp

end FatTree.Exits.K40.Sol
