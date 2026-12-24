import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Deliver

/-!
# The converges-before graph

Three converged predicates per router (`Idx`):

* `conn`: its main RIB resolves the addresses of its BGP neighbors (from its connected routes);
* `orig`: its main RIB holds the connected route of the destination (only `edge0_0` has one);
* `sel`: it selects a BGP route for the destination that it sends to its neighbors: one it
  originated, or one active in its main RIB.

CB-roots: `conn` at every router; `orig` at `edge0_0`; `sel` at `edge0_0` given its own `orig`.
CB-edges: `sel` over every link that delivers the destination (`delivers`: up from `edge0_0`
to the cores, down from them), given the receiver's own `conn`.
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree Std.WP
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The converged predicates of a router, by number: `conn` (0), `orig` (1), `sel` (2). -/
abbrev Idx := Nat

section
variable (M : Network)

/-- The converged predicates. -/
def Q (v : Fin M.size) : Idx → RouterState → Prop
  | 0, x => ∀ l ∈ M.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | 1, x => ∃ c ∈ x.main, c.network = FatTree.dst ∧ c.protocol = .connected ∧
      c.bgp = none ∧ c.generated = false
  | _, x => ∃ y ∈ x.bgpBest, y.network = FatTree.dst ∧ y.bgp.isSome = true ∧
      (y.bgp.map (·.receivedFrom) = some .self ∨ (Rib.ofRoutes x.main).isActive y = true)

/-- The CB-roots. -/
def roots : List (Root M.size Idx) :=
  (List.finRange M.size).map (fun v => { router := v, concl := 0 }) ++
    if h : e00 < M.size then
      [{ router := ⟨e00, h⟩, concl := 1 }, { router := ⟨e00, h⟩, own := [1], concl := 2 }]
    else []

/-- The CB-edges. -/
def edges : List (Edge M.size Idx) :=
  (List.finRange M.size).flatMap fun v =>
    (M.routers[v].bgpLinks.toList.filter fun l => delivers (role l.sender) (role v.val)).filterMap
      fun l => if h : l.sender < M.size then
        some { src := ⟨l.sender, h⟩, prem := 2, dst := v, own := [0], concl := 2 }
      else none

end

theorem mem_edges {M : Network} {e : Edge M.size Idx} (he : e ∈ edges M) :
    ∃ v : Fin M.size, ∃ l ∈ M.routers[v].bgpLinks, ∃ h : l.sender < M.size,
      delivers (role l.sender) (role v.val) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := 2, dst := v, own := [0], concl := 2 } := by
  unfold edges at he
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  obtain ⟨hl, hd⟩ := List.mem_filter.mp hl
  split at he
  · rename_i h
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hd, (Option.some.inj he).symm⟩
  · cases he

/-- The delivering links of a network, as `deliverLinks` lists those of `N`. -/
def deliverLinksOf (M : Network) : List (LinkSpec (Nat × Nat)) :=
  M.routers.toList.flatMap fun r => (r.bgpLinks.toList.filter fun l =>
    delivers (role l.sender) (role r.index)).map fun l =>
      { sender := l.sender, receiver := r.index, session := l.session
        label := (role l.sender, role r.index) }

theorem deliverTable_links : deliverTable.links = deliverLinksOf N := by
  simp only [deliverTable, deliverLinks, deliverLinksOf]

theorem mem_deliverLinksOf {M : Network} {r : Router} (hr : r ∈ M.routers) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) (hd : delivers (role l.sender) (role r.index) = true) :
    LinkSpec.mk l.sender r.index l.session false (role l.sender, role r.index) ∈
      deliverLinksOf M := by
  unfold deliverLinksOf
  refine List.mem_flatMap.mpr ⟨r, Array.mem_toList_iff.mpr hr, ?_⟩
  exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, hd⟩, rfl⟩

theorem deliver_vc_N {spec : LinkSpec (Nat × Nat)} (h : spec ∈ deliverLinksOf N)
    (hm : spec.main = false) (y : Route)
    (hyn : y.network = FatTree.dst) (hpre : P spec.label.1 y ∧ y.bgp.isSome = true) :
    Triple (transfer (configAt FatTree.Guarded.K40.snapshot spec.sender)
      (configAt FatTree.Guarded.K40.snapshot spec.receiver) spec.session y) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip spec.session.remoteIp) (fun _ => False) := by
  have hvc := deliver_vc spec (by rw [deliverTable_links]; exact h) y
    (by intro q hq; simp only [deliverTable, Option.some.injEq] at hq; rw [hyn, hq])
    (by simp only [deliverTable]; exact hpre)
  rw [hm] at hvc
  simp only [deliverTable, xfer] at hvc
  exact hvc

section
variable {M : Network} (hM : M = N)
include hM

omit hM in
theorem states_fin (Y : Fin M.size → RouterState) (v : Fin M.size) : M.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem update_shape (v : Fin M.size) (Y : Fin M.size → RouterState) (x : Input)
    (hx : Quiet M v x) :
    ∃ st, M.routers[v].step M.routers (M.states Y) x = .ok st ∧ M.system.update v Y x = st :=
  update_ok M (stepCheck_ok hM) v Y x (by intro a ha; rw [hx] at ha; simp at ha)

/-- **CB-root `conn`**: a router's main RIB resolves its neighbors after any update. -/
theorem root_conn (v : Fin M.size) (Y : Fin M.size → RouterState) (x : Input) (hx : Quiet M v x)
    (hY : ∀ w : Fin M.size, Inv w.val (Y w)) : Q M v 0 (M.system.update v Y x) := by
  have hinv := inv_update hM v Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_shape hM v Y x hx
  rw [heq] at hinv ⊢
  have hR := runs hM v
  obtain ⟨p, hp, _, _⟩ := hR.bgp
  obtain ⟨_, _, _, _, stat, gens, _, _, hmain⟩ := step_shape hst hp hR.ospf hR.isis
  intro l hl
  obtain ⟨_, _, _, _, y, hy, hnr, hn⟩ := link_facts hM hl
  have hfwd := hinv.2.tables.1
  rw [hmain] at hfwd ⊢
  exact resolvable_of_base (Array.mem_append_left _ <| Array.mem_append_left _ <|
    Array.mem_append_left _ <| Array.mem_append_left _ <| Array.mem_append_left _ hy) hnr hfwd hn

/-- At `edge0_0`, every candidate for the destination was originated by it. -/
theorem cands_e00 {v : Fin M.size} (hv : v.val = e00) {Y : Fin M.size → RouterState} {x : Input}
    (hx : Quiet M v x) (hY : ∀ w : Fin M.size, Inv w.val (Y w)) {p : BgpProcess}
    (hp : M.routers[v].bgp = some p) {cands : Array Route}
    (hc : M.routers[v].bgpCandidates M.routers p (M.states Y) (M.states Y M.routers[v].index)
      (Rib.ofRoutes (M.states Y M.routers[v].index).main) x = .ok cands) :
    ∀ c ∈ cands, c.network = FatTree.dst → Q0 c := by
  have hR := runs hM v
  have h0 : role v.val = 0 := (role_zero_iff hM v).mpr hv
  obtain ⟨hrid, hadm, hres, -⟩ := orig_facts hM hv hp
  have hs := states_inv hM hY
  have hagg : p.aggregates.all (outsideB blk ·.network) = true := by
    obtain ⟨p', hp', _, ha⟩ := hR.bgp
    rw [hp] at hp'; cases hp'; exact ha
  have hold : Every (FitsP blk (PI v.val)) (M.states Y M.routers[v].index).main := by
    rw [index_eq hM]; exact (Every.ofKeepsP (hs v.val).1).1
  have := bgpCandidates_fits (block := blk) (Q := Q0) (Pold := PI v.val) (Pk := PI)
    (M := fun _ _ => False) hc hR.announcements hagg
    (fun name mech hm pol hpol x _ hin z hz _ =>
      origin_fits (hres name mech hm pol hpol) hrid hadm (inBlock_iff.mp hin) hz)
    (by intro ip s hs; rw [hR.external] at hs; simp at hs)
    (fun l hl _ _ => (link_facts hM hl).2.2.1) (fun l hl _ _ => (link_facts hM hl).2.2.2.1)
    (fun l hl k hk x hxP hin => (send_fits_post hM hl hk hxP hin).mono
      (fun z hz => by rw [h0] at hz; exact hz.elim))
    hold (by intro a ha; rw [hx] at ha; simp at ha)
    (fun l _ => (Every.ofKeepsP (hs l.sender).1).1)
    (fun l _ => (Every.ofKeepsP (hs l.sender).1).2.2.1)
  intro c hc hn
  exact this c hc (inBlock_iff.mpr hn)

/-- **CB-root `orig`**: `edge0_0`'s main RIB holds the connected route of the destination after
any update. -/
theorem root_orig {v : Fin M.size} (hv : v.val = e00) (Y : Fin M.size → RouterState) (x : Input)
    (hx : Quiet M v x) (hY : ∀ w : Fin M.size, Inv w.val (Y w)) :
    Q M v 1 (M.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_shape hM v Y x hx
  rw [heq]
  have hR := runs hM v
  have h0 : role v.val = 0 := (role_zero_iff hM v).mpr hv
  obtain ⟨p, hp, hmp, _⟩ := hR.bgp
  obtain ⟨cands, hc, _, hbest, stat, gens, hstat, hgens, hmain⟩ := step_shape hst hp hR.ospf hR.isis
  have hQ0 := cands_e00 hM hv hx hY hp hc
  obtain ⟨y0, hy0, hn0⟩ := (base_e00 hM h0).2
  have hy0p := (base_e00 hM h0).1 y0 hy0 hn0
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hexp] at hmain
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := M.routers[v].base ++ stat ++ gens ++ #[] ++ #[] ++
      st.bgpBest.filter (!·.nonRouting)) (p := FatTree.dst) ⟨y0, Array.mem_append_left _ <| Array.mem_append_left _ <|
    Array.mem_append_left _ <| Array.mem_append_left _ <| Array.mem_append_left _ hy0, hn0, hy0p.2.2.2⟩
  refine ⟨y, hmain ▸ hy, hyn, ?_⟩
  have hyL := mem_mainRib hy
  simp only [Array.mem_append, Array.mem_filter] at hyL
  rcases hyL with ((((h | h) | h) | h) | h) | h
  · exact ((base_e00 hM h0).1 y h hyn).elim fun a b => ⟨a, b.1, b.2.1⟩
  · have := Array.all_eq_true'.mp hR.statics y (hstat y h)
    simp [outsideB, blk, hyn] at this
  · obtain ⟨g, hg, hgn⟩ := hgens y h
    have := Array.all_eq_true'.mp hR.generated g hg
    simp [outsideB, blk, ← hgn, hyn] at this
  · simp at h
  · simp at h
  · have hyc : y ∈ cands := mem_selectBgp (Or.inr (hbest ▸ h.1))
    have := (hQ0 y hyc hyn).2.1
    simp [this] at h

/-- **CB-root `sel` at `edge0_0`**: given its connected route of the destination, `edge0_0`
selects a route it originated. -/
theorem root_sel {v : Fin M.size} (hv : v.val = e00) (Y : Fin M.size → RouterState) (x : Input)
    (hx : Quiet M v x) (hY : ∀ w : Fin M.size, Inv w.val (Y w)) (hown : Q M v 1 (Y v)) :
    Q M v 2 (M.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_shape hM v Y x hx
  rw [heq]
  have hR := runs hM v
  obtain ⟨p, hp, _, _⟩ := hR.bgp
  obtain ⟨cands, hc, _, hbest, _, _, _, _, _⟩ := step_shape hst hp hR.ospf hR.isis
  obtain ⟨hrid, hadm, hres, pol, hpol⟩ := orig_facts hM hv hp
  obtain ⟨c, hcm, hcn, hcp, hcb, hcg⟩ := hown
  have hm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      bgpOrigination M.routers[v].config p := by
    unfold bgpOrigination; split <;> simp
  obtain ⟨z, hz⟩ := origin_some (mech := .redistribute) (hres _ _ hm pol hpol) hrid hadm hcn hcp
    hcb hcg
  have hcm' : c ∈ (M.states Y M.routers[v].index).main := by
    rw [index_eq hM, states_fin]; exact hcm
  obtain ⟨c', hc', hc'n⟩ := cand_of_origin hc hm hpol hcm' hz
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (M.states Y M.routers[v].index).main)
    (old := (M.states Y M.routers[v].index).bgp) hc'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hzn : z.network = FatTree.dst := (LeanBatfish.Reasoning.redistribute_network hz).trans hcn
  have hb0 := cands_e00 hM hv hx hY hp hc b hbc (by rw [hbn, hc'n, hzn])
  refine ⟨b, hbest ▸ hb, by rw [hbn, hc'n, hzn], ?_, Or.inl hb0.2.2⟩
  have := hb0.2.2
  cases hbb : b.bgp with
  | none => rw [hbb] at this; cases this
  | some _ => rfl

omit hM in
theorem delivers_dst {s d : Nat} (h : delivers s d = true) : d ≠ 0 := by
  simp only [delivers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem edge_ht {v : Fin M.size} {l : BgpLink} (hl : l ∈ M.routers[v].bgpLinks)
    (hlt : l.sender < M.size) (hd : delivers (role l.sender) (role v.val) = true) {y : Route}
    (hyn : y.network = FatTree.dst) (hyu : PI l.sender y) (hys : y.bgp.isSome = true) :
    Triple (transfer M.routers[(⟨l.sender, hlt⟩ : Fin M.size)].config M.routers[v].config
      l.session y) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp) (fun _ => False) := by
  have h1 := mem_deliverLinksOf (Array.getElem_mem v.isLt) hl (by rw [index_eq' hM]; exact hd)
  have h2 := (congrArg (fun X => LinkSpec.mk l.sender M.routers[v.val].index l.session false
    (role l.sender, role M.routers[v.val].index) ∈ deliverLinksOf X) hM).mp h1
  have hvc := deliver_vc_N h2 rfl y hyn ⟨by simpa [PI] using hyu, hys⟩
  rw [config_eq hM ⟨l.sender, hlt⟩, config_eq hM v]
  simp only [index_eq' hM] at hvc
  exact hvc

theorem edge_hres {v : Fin M.size} {Y : Fin M.size → RouterState} (hconn : Q M v 0 (Y v))
    {l : BgpLink} (hl : l ∈ M.routers[v].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes (M.states Y M.routers[v].index).main)
      l.session.remoteIp = true := by
  rw [index_eq hM, states_fin]; exact hconn l hl

theorem edge_hother {v : Fin M.size} (hv0 : role v.val ≠ 0) {stat gens : Array Route}
    (hstat : ∀ y ∈ stat, y ∈ M.routers[v].conditionalStatics)
    (hgens : ∀ y ∈ gens, ∃ g ∈ M.routers[v].vrf.generatedRoutes, y.network = g.network) :
    ∀ z ∈ M.routers[v].base ++ stat ++ gens, z.network ≠ FatTree.dst := by
  have hR := runs hM v
  intro z hz hzn
  simp only [Array.mem_append] at hz
  rcases hz with (h | h) | h
  · exact base_outside hM hv0 z h hzn
  · have := Array.all_eq_true'.mp hR.statics z (hstat z h)
    simp [outsideB, blk, hzn] at this
  · obtain ⟨g, hg, hgn⟩ := hgens z h
    have := Array.all_eq_true'.mp hR.generated g hg
    simp [outsideB, blk, ← hgn, hzn] at this

/-- **CB-edge `sel`**: over a delivering link, once the sender selects a route it sends and the
receiver resolves its neighbors, the receiver selects a route active in its main RIB. -/
theorem edge_sel {e : Edge M.size Idx} (he : e ∈ edges M) (Y : Fin M.size → RouterState)
    (x : Input) (hx : Quiet M e.dst x) (hY : ∀ w : Fin M.size, Inv w.val (Y w))
    (hprem : Q M e.src 2 (Y e.src)) (hown : ∀ j ∈ e.own, Q M e.dst j (Y e.dst)) :
    Q M e.dst 2 (M.system.update e.dst Y x) := by
  obtain ⟨v, l, hl, hlt, hd, rfl⟩ := mem_edges he
  simp only at hx hprem hown ⊢
  have hconn : Q M v 0 (Y v) := hown 0 (by simp)
  have hv0 : role v.val ≠ 0 := delivers_dst hd
  have hinv := inv_update hM v Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_shape hM v Y x hx
  rw [heq] at hinv ⊢
  have hR := runs hM v
  obtain ⟨p, hp, hmp, _⟩ := hR.bgp
  obtain ⟨cands, hc, _, hbest, stat, gens, hstat, hgens, hmain⟩ := step_shape hst hp hR.ospf hR.isis
  -- The sender's selected route.
  obtain ⟨y, hy, hyn, hys, hykeep⟩ := hprem
  have hRu := runs hM ⟨l.sender, hlt⟩
  obtain ⟨pk, hpk, _, _⟩ := hRu.bgp
  have hk : M.routers[l.sender]? = some M.routers[(⟨l.sender, hlt⟩ : Fin M.size)] :=
    Array.getElem?_eq_getElem hlt
  have hyu : PI l.sender y := by
    exact (Every.ofKeepsP (hY ⟨l.sender, hlt⟩).1).2.2.1 y hy (inBlock_iff.mpr hyn)
  have ht := edge_ht hM hl hlt hd hyn hyu hys
  -- A candidate for the destination.
  have hkeep : (l.session.reverse.advertiseInactive ||
      (M.routers[(⟨l.sender, hlt⟩ : Fin M.size)].config.exportBgpFromBgpRib && (y.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable y pk.clientToClientReflection l.session.reverse ||
      (Rib.ofRoutes (M.states Y l.sender).main).isActive y) = true := by
    have hsu : M.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_fin Y ⟨l.sender, hlt⟩
    rw [hsu]
    rcases hykeep with h | h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inl (Or.inl (Or.inr ⟨hRu.fromRib, h⟩))
    · simp [h]
  have hres := edge_hres hM hconn hl
  have hyX : y ∈ (M.states Y l.sender).bgpBest := by
    rw [show M.states Y l.sender = Y ⟨l.sender, hlt⟩ from states_fin Y ⟨l.sender, hlt⟩]; exact hy
  obtain ⟨c, hcc, hcn⟩ := cand_of_link hc hl hk hpk (link_facts hM hl).2.2.1 hyX hkeep hres ht
  -- The selection.
  have hother := edge_hother hM hv0 hstat hgens
  have hP : ∀ z ∈ st.bgpBest, z.network = FatTree.dst → z.bgp.isSome = true ∧ z.nonRouting = false := by
    intro z hz hzn
    have := (Every.ofKeepsP hinv.1).2.2.1 z hz (inBlock_iff.mpr hzn)
    obtain ⟨hb, hnr⟩ := pi_bgp hM hv0 (role_le hM v) this
    refine ⟨?_, hnr⟩
    simp only [Route.isBgpRoute, Bool.and_eq_true] at hb
    exact hb.1
  obtain ⟨z, hz, hzn, hzs, hza⟩ := sel_of_cand hbest hmain hmp hother hP hcc (hcn.trans hyn)
  exact ⟨z, hz, hzn, hzs, Or.inr hza⟩

end

end VF40
