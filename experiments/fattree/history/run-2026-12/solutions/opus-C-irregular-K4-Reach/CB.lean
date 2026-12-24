import experiments.fattree.runs.trial.Main

/-!
# The converges-before graph

Two predicates per router (`Idx`): `conn`, its main RIB resolves the addresses of its BGP
neighbors (and, at `edge0_0`, holds a routing route for the destination); `sel`, it selects a
BGP route for the destination, of its role. Roots: `conn` at every router, `sel` at `edge0_0`
(from its own `conn`). Edges: `sel` along `cbLinks`, from `edge0_0` up to the cores and down to
every router, each needing the receiver's own `conn`.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt Std.WP IndexedCBGraph

inductive Idx | conn | sel
  deriving DecidableEq, Repr

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, st =>
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes st.main) l.session.remoteIp = true) ∧
    (v.val = 12 → ∃ y ∈ st.main, y.network = FatTree.dst ∧ y.nonRouting = false)
  | .sel, st => ∃ y ∈ st.bgpBest, y.network = FatTree.dst ∧ BgpOf (roleOf v.val) y

def v12 : Fin network.size := ⟨12, lt12⟩

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := v12, own := [.conn], concl := .sel }]

def mkEdge (p : Nat × Nat) : Option (Edge network.size Idx) :=
  if hu : p.1 < network.size then
    if hw : p.2 < network.size then
      some { src := ⟨p.1, hu⟩, prem := .sel, dst := ⟨p.2, hw⟩, own := [.conn], concl := .sel }
    else none
  else none

def edges : List (Edge network.size Idx) := cbLinks.filterMap mkEdge

theorem edges_ok : ∀ e ∈ edges, e.src ≠ e.dst := by native_decide

theorem connected_ok : ∀ v : Fin network.size, connected roots edges v .sel = true := by
  native_decide

/-- An edge comes from a session of `cbLinks`. -/
theorem edge_link {e : Edge network.size Idx} (he : e ∈ edges) :
    e.prem = .sel ∧ e.concl = .sel ∧ e.own = [.conn] ∧
    cbLinks.contains (e.src.val, e.dst.val) = true ∧
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val := by
  simp only [edges, List.mem_filterMap] at he
  obtain ⟨⟨u, w⟩, hp, he⟩ := he
  simp only [mkEdge] at he
  split at he
  · split at he
    · simp only [Option.some.injEq] at he
      subst he
      refine ⟨rfl, rfl, rfl, by simpa using hp, ?_⟩
      have h := List.all_eq_true.mp cbLinks_ok _ hp
      simp only [Bool.and_eq_true, Array.any_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨_, hw⟩, _⟩, l, hl, hs⟩ := h
      have hw : w < network.size := of_decide_eq_true hw
      have he : network.routers[w]! = network.routers[(⟨w, hw⟩ : Fin network.size)] :=
        getElem!_pos network.routers w hw
      rw [he] at hl
      exact ⟨l, hl, hs⟩
    · cases he
  · cases he

/-! ## Roots -/

theorem mem_base {r : Router} {stat gens o i e : Array Route} {y : Route} (hy : y ∈ r.base) :
    y ∈ r.base ++ stat ++ gens ++ o ++ i ++ e := by
  simp [hy]

theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

/-- **The `conn` roots**: after any update, a router's main RIB resolves its neighbors' addresses
(its connected routes), and `edge0_0`'s holds a routing route for the destination. -/
theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwd, _, hb12, _⟩ := facts v
  have hf := (AllFwd.tables (step_fwd hst hfwd (allFwd_states hY) (by simp))).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun l hl => ?_, fun h12 => ?_⟩
  · obtain ⟨y, hy, hyn, hynr⟩ := (links_facts hl).2.2.2.2.2
    obtain ⟨z, hz, hzn⟩ := mainRib_nonempty ⟨y, mem_base hy, hyn, hynr⟩
    rw [hmain]
    exact resolvable_mainRib hz (hf z (hmain ▸ hz)) _ hzn
  · obtain ⟨y, hy, hyn, hynr⟩ := hb12 h12
    obtain ⟨z, hz, hzn⟩ := mainRib_nonempty ⟨y, mem_base hy, hyn, hynr⟩
    exact ⟨z, hmain ▸ hz, hzn, nonRouting_of_mainRib hz⟩

/-- The BGP RIB an update builds, from its candidates. -/
theorem update_cands (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) :
    ∃ st p cands, network.system.update v Y #[] = st ∧ network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 ∧
      Every (FitsP block (BgpOf (roleOf v.val))) cands := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbgp, _⟩ := facts v
  obtain ⟨p, hp⟩ : ∃ p, network.routers[v].bgp = some p := by
    revert hbgp; cases network.routers[v].bgp <;> simp
  obtain ⟨_, _, _, _, _, _, hbs, _⟩ := step_parts hst
  rw [states_index] at hbs
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbs
  refine ⟨st, p, cands, hupd, hp, hc, congrArg Prod.snd heq, candsFit v hY (hY v).1 hp hc⟩

/-- A candidate for the destination gives a selected route for it, of the router's role. -/
theorem sel_of_cand {v : Fin network.size} {st : RouterState} {p : BgpProcess} {main : Rib}
    {old cands : Array Route}
    (hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) main old cands).2)
    (hfit : Every (FitsP block (BgpOf (roleOf v.val))) cands) {c : Route} (hc : c ∈ cands)
    (hcn : c.network = FatTree.dst) : Q v .sel st := by
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := main) (old := old) hc
  refine ⟨b, hbest ▸ hb, hbn.trans hcn, ?_⟩
  exact hfit b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr (hbn.trans hcn))

/-- **The `sel` root at `edge0_0`**: once its main RIB holds a routing route for the
destination, it originates its BGP route and selects one. -/
theorem root_sel (Y : Fin network.size → RouterState) (x : Input) (hx : Quiet network v12 x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q v12 .conn (Y v12)) :
    Q v12 .sel (network.system.update v12 Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, p, cands, hupd, hp, hc, hbest, hfit⟩ := update_cands v12 Y hY
  rw [hupd]
  obtain ⟨y, hy, hyn, hynr⟩ := hown.2 rfl
  have hyc : ConnOf y := by
    have := (Every.ofKeepsP (hY v12).1).1 y hy (inBlock_iff.mpr hyn)
    rcases this with h | h
    · exact h
    · exact absurd h.1 (by simp [hynr])
  have hp12 : p = p12 := by
    have := bgp12
    simp only [getElem!_pos network.routers 12 lt12] at this
    exact Option.some.inj (hp.symm.trans this)
  subst hp12
  have hcfg := configs v12
  have hpol : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      network.routers[v12].config.routingPolicies.find? =
      some (((Staged.configAt snapshot 12).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~").get!) := by
    rw [hcfg]
    simp only [Option.bind_some]
    exact (Option.some_get! _ redistPolicy12).symm
  have hcfg' : network.routers[v12].config = Staged.configAt snapshot 12 := hcfg
  have hnm : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[v12].config p12 := by
    rw [hcfg', origination12]; simp
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (redist12 y hyn hyc)
  have ho' : Bgp.redistribute network.routers[v12].config p12
      (((Staged.configAt snapshot 12).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~").get!) .redistribute y = .ok (some z) := by
    rw [hcfg']; exact ho
  obtain ⟨c, hc', hcn⟩ := bgpCandidates_originated hc hnm hpol hy ho'
  exact sel_of_cand hbest hfit hc' (hcn.trans ((LeanBatfish.Reasoning.redistribute_network ho').trans hyn))

/-! ## Edges -/

/-- **The `sel` edges**: once the sender selects a route of its role for the destination and the
receiver's main RIB resolves its neighbors, the receiver selects one too. -/
theorem edge_sel {e : Edge network.size Idx} (he : e ∈ edges) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Quiet network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Q e.dst j (Y e.dst)) :
    Q e.dst e.concl (network.system.update e.dst Y x) := by
  obtain ⟨hprem, hconcl, hownl, hcb, l, hl, hls⟩ := edge_link he
  rw [hprem] at hsrc
  rw [hconcl]
  rw [hownl] at hown
  have hconn := hown .conn (by simp)
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, p, cands, hupd, hp, hc, hbest, hfit⟩ := update_cands e.dst Y hY
  rw [hupd]
  obtain ⟨y, hy, hyn, hyb⟩ := hsrc
  have hs := (links_facts hl).1
  have hku : (⟨l.sender, hs⟩ : Fin network.size) = e.src := Fin.ext hls
  have hcb' : cbLinks.contains (l.sender, e.dst.val) = true := by rw [hls]; exact hcb
  have hnet : ∀ p, deliverTable.net = some p → y.network = p := by
    intro p hp
    simp only [deliverTable, Option.some.injEq] at hp
    exact hp ▸ hyn
  have ht := deliver_link hl hcb' y hnet (by simpa [deliverTable, hls] using hyb)
  simp only [deliverTable, Staged.xfer] at ht
  obtain ⟨ex, hex, z, hz, hnh⟩ := through_of_triple ht
  have hk : network.routers[l.sender]? = some network.routers[(⟨l.sender, hs⟩ : Fin network.size)] :=
    getElem?_pos network.routers l.sender hs
  rw [← configs ⟨l.sender, hs⟩] at hex
  rw [← configs e.dst] at hz
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbgpk, _⟩ := facts ⟨l.sender, hs⟩
  obtain ⟨pk, hpk⟩ : ∃ pk, network.routers[(⟨l.sender, hs⟩ : Fin network.size)].bgp = some pk := by
    revert hbgpk; cases network.routers[(⟨l.sender, hs⟩ : Fin network.size)].bgp <;> simp
  have hy' : y ∈ (network.states Y l.sender).bgpBest := by
    rw [states_of hs, hku]; exact hy
  have hexm := exports_mem_adv hxs hpk (links_facts hl).2.2.1 (links_facts hl).2.2.2.1 hy' hex
  have hres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
    unfold resolvedIn
    rw [hnh]
    simp [hconn.1 l hl]
  obtain ⟨c, hc', hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs ex hexm z hz hres
  have hcn : c.network = FatTree.dst := by
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, (LeanBatfish.Reasoning.importRoute_network hz).1,
      (LeanBatfish.Reasoning.exportRoute_network hex).1, hyn]
  exact sel_of_cand hbest hfit hc' hcn

end FatTree.Irregular.K4.Trial
