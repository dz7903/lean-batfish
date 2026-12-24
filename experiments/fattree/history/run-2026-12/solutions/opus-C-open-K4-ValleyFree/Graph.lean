import experiments.fattree.runs.trial.Inv

/-!
# The CB-graph

Converged predicates (`Q`), for each router `v`:
* `conn`: the addresses of the router's neighbors resolve in its main RIB, and `edge0_0`'s main
  RIB holds its connected route for the destination (every update puts the connected routes in
  the main RIB);
* `best`: the router selects a BGP route for the destination that it advertises: active in
  its main RIB, or originated by itself.

Roots: `conn` at every router; `best` at `edge0_0`, which originates the destination from its
connected route. Edges: `best` goes from a router to a neighbor (`cbEdges`) whose `conn` holds:
the sender advertises its route, the solver says the link delivers a route of the receiver's
interface, its next hop resolves, so the receiver has a candidate, selects a route, and that
route is active since all the receiver's routes for the destination have the same distance and
metric.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  LeanBatfish.Reasoning Std.WP

/-! ## The invariant -/

def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

theorem states_sender (Y : Fin network.size → RouterState) {i : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) :
    network.states Y l.sender = Y ⟨l.sender, sender_lt hl⟩ := by
  simp [Network.states, sender_lt hl]

theorem inv_step (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) x = .ok st) : Inv v st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hol, hil, _⟩ := chk_parts v
  have := step_blockP (M := fun _ _ _ => True) h (blockRouterP v)
    (by rw [index_eq, states_eq]; exact hY v) (fun _ _ _ => trivial)
    (by intro l hl; simp only [Array.isEmpty_iff] at hol; rw [hol] at hl; simp at hl)
    (by intro l hl; simp only [Array.isEmpty_iff] at hil; rw [hil] at hl; simp at hl)
    (by intro l hl; rw [states_sender Y hl]; exact hY _)
  rw [index_eq] at this
  exact this

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  show Inv v (network.routers[v].update network.routers (network.states Y) x)
  unfold Router.update
  split
  · rename_i st h; exact inv_step v Y x hY h
  · rw [index_eq, states_eq]; exact hY v

/-! ## Updates succeed -/

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem open_nextHop {v : Fin network.size} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]
  simp [FatTree.announcement, Route.nextHopIp?]

/-! ## The converged predicates -/

inductive Idx where
  | conn
  | best
  deriving DecidableEq, Hashable, Repr

/-- The addresses of the router's neighbors resolve in its main RIB, and `edge0_0`'s main RIB
holds a connected route for the destination, without BGP attributes. -/
def Qc (v : Fin network.size) (X : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (v.val = 12 → ∃ y ∈ X.main, y.network = FatTree.dst ∧ y.bgp = none ∧ y.generated = false ∧
    y.metric = 0 ∧ y.protocol = .connected)

/-- The router selects a BGP route for the destination that it advertises. -/
def Qb (X : RouterState) : Prop :=
  ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧
    ((Rib.ofRoutes X.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn => Qc v
  | .best => Qb

theorem morePreferred_zero (k : Nat × Nat) : Rib.morePreferred k (0, 0) = false := by
  simp [Rib.morePreferred]

/-- Every update gives a main RIB with the base routes. -/
theorem base_update (v : Fin network.size) {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    (∀ y ∈ network.routers[v].base, y ∈ st.main) ∧ ∃ rs, st.main = mainRib rs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun y hy => ?_, ⟨_, hmain⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbase, _, _⟩ := chk_parts v
  have hb := Array.all_eq_true'.mp hbase y hy
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨⟨⟨_, hnr⟩, hadm⟩, hmet⟩ := hb
  rw [hmain]
  refine mem_mainRib_of_least (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hnr
    fun y' _ _ _ => ?_
  simp only [Rib.mainPreference, hadm, hmet]
  exact morePreferred_zero _

/-- `conn` holds after every update. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) : Qc v (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y x (open_nextHop hx)
  rw [hupd]
  obtain ⟨hbase, rs, hrs⟩ := base_update v hst
  refine ⟨fun l hl => ?_, fun h12 => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hres⟩ := chk_parts v
    have := Array.all_eq_true'.mp hres l hl
    obtain ⟨y, hy, hyc⟩ := Array.any_eq_true'.mp this
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hyc
    have hym := hbase y hy
    rw [hrs] at hym ⊢
    exact resolvable_mainRib hym hyc.1 (by decide) hyc.2
  · have hv : v = fin 12 := Fin.ext (by rw [h12, fin_val (by decide)])
    subst hv
    have hr12 : network.routers[fin 12] = network.routers[12]! := by
      rw [getElem!_pos network.routers 12 (by rw [← Network.size, size_eq]; decide)]; rfl
    have h2 := r12_chk.2
    rw [← hr12] at h2
    obtain ⟨y0, hy0, hy0c⟩ := Array.any_eq_true'.mp h2
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hy0c
    obtain ⟨⟨⟨⟨hn0, hb0⟩, hg0⟩, hm0⟩, hpr0⟩ := hy0c
    exact ⟨y0, hbase y0 hy0, hn0, hb0, hg0, hm0, hpr0⟩
theorem bgp_some (v : Fin network.size) : ∃ p, network.routers[v].bgp = some p ∧
    p.aggregates.all (outsideB block ·.network) = true ∧ (Bgp.ribSettings p).multipath = false := by
  have h3 := (chk_parts v).2.2.1
  cases hp : network.routers[v].bgp with
  | none => rw [hp] at h3; cases h3
  | some p =>
    rw [hp] at h3
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    exact ⟨p, rfl, h3⟩

theorem redistPol_some : ((configAt snapshot 12).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide

theorem fin12_val : (fin 12).val = 12 := fin_val (by decide)

/-- The candidates of a router's BGP RIB for the destination are in its interface. -/
theorem cands_fit (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p (network.states Y)
      (network.states Y network.routers[v].index)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main) x = .ok cands) :
    Every (FitsP block (Bmk (iface v.val))) cands := by
  obtain ⟨_, hann, _, _, _, _, _, _, _, _, _, _, hlinks, hext, _⟩ := chk_parts v
  obtain ⟨_, hp', hagg, _⟩ := bgp_some v
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_fits (Pold := P network.routers[v].index) (Pk := P)
    (M := fun _ _ => True) h hann hagg ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => trivial) ?_ ?_
  · intro name mech hm pol hpol y hy hin
    have := origin_fits v p hp name mech hm pol hpol y hy hin
    rwa [index_eq] at this
  · intro ip s hs y _ hin z hz
    have := Array.all_eq_true'.mp hext (ip, s) hs
    exact (import_none_of_rejects this (inBlock_iff.mp hin) hz).elim
  · intro l hl k _
    have := Array.all_eq_true'.mp hlinks l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2
  · intro l hl k _
    have := Array.all_eq_true'.mp hlinks l hl
    simp only [Bool.and_eq_true] at this
    exact this.2
  · intro l hl k hk y hy hin
    exact send_fits v hl hk hy hin
  · rw [index_eq, states_eq]; exact (Every.ofKeepsP (hY v)).1
  · intro l hl; rw [states_sender Y hl]; exact (Every.ofKeepsP (hY _)).1
  · intro l hl; rw [states_sender Y hl]; exact (Every.ofKeepsP (hY _)).2.2.1

/-- **The root at `edge0_0`**: with its connected route in its main RIB, `edge0_0` originates
the destination and selects a route it originated. -/
theorem best_root (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network (fin 12) x) (hY : ∀ w, Inv w (Y w))
    (hc : Qc (fin 12) (Y (fin 12))) : Qb (network.system.update (fin 12) Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok (fin 12) Y x (open_nextHop hx)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, _⟩ := bgp_some (fin 12)
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  have hfit := cands_fit (fin 12) Y x hY hp hcands
  -- The connected route for the destination.
  have hr12 : network.routers[fin 12] = network.routers[12]! := by
    rw [getElem!_pos network.routers 12 (by rw [← Network.size, size_eq]; decide)]; rfl
  have h1 := r12_chk.1
  rw [← hr12, hp] at h1
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨y0, hy0, hn0, hb0, hg0, hm0, hpr0⟩ := hc.2 fin12_val
  have hy0m : y0 ∈ (network.states Y network.routers[fin 12].index).main := by
    rw [index_eq, states_eq]; exact hy0
  -- Its redistribution.
  have hexp := (chk_parts (fin 12)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcfg : network.routers[fin 12].config = configAt snapshot 12 := by
    rw [config_eq, fin12_val]
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (orig_deliver p y0 hb0 hg0 hm0 hn0 hpr0)
  have hm : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[fin 12].config p := by
    unfold bgpOrigination; rw [h1.1]; split <;> simp
  have hpol : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      network.routers[fin 12].config.routingPolicies.find? = some redistPol := by
    rw [hcfg]
    simp only [Option.bind_some, redistPol]
    exact (Option.some_get! _ redistPol_some).symm
  rw [← hcfg] at ho
  obtain ⟨c, hc, hcn⟩ := bgpCandidates_orig hcands hm hpol hy0m ho
  have hzn := redistribute_network ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[fin 12].index).main)
    (old := (network.states Y network.routers[fin 12].index).bgp) hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[fin 12].index).main)
      (network.states Y network.routers[fin 12].index).bgp cands).2 := congrArg Prod.snd heq
  have hbn' : b.network = FatTree.dst := by rw [hbn, hcn, hzn, hn0]
  have hbb := hfit b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr hbn')
  rw [fin12_val] at hbb
  obtain ⟨a, ha, _, _, _, _, _, _, hself⟩ := hbb
  simp only [iface, ↓reduceIte] at hself
  refine ⟨b, hbest ▸ hb, hbn', by simp [ha], Or.inr (by simp [ha, hself])⟩

theorem bmk_learned {i : Iface} (hi : i.2.2 = false) {r : Route} (h : Bmk i r) :
    r.bgp.isSome = true ∧ r.metric = 0 ∧ r.admin = 20 ∧ r.nonRouting = false := by
  obtain ⟨a, ha, _, _, _, _, _, hm, hl⟩ := h
  simp only [hi, Bool.false_eq_true, ↓reduceIte] at hl
  exact ⟨by simp [ha], hm, hl.2.1, hl.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **A CB-edge**: a router whose neighbor selects and advertises a route for the destination,
and whose main RIB has its base routes, selects and advertises one too. -/
theorem best_edge (u v : Fin network.size) (huv : (u.val, v.val) ∈ cbEdges)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Open network v x)
    (hY : ∀ w, Inv w (Y w)) (hQu : Qb (Y u)) (hQv : Qc v (Y v)) :
    Qb (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y x (open_nextHop hx)
  have hinv : Inv v st := inv_step v Y x hY hst
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hmp⟩ := bgp_some v
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  -- The link of the edge.
  have he := List.all_eq_true.mp cbEdges_chk _ huv
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨⟨_, _⟩, hv12⟩, horig⟩, hlink⟩ := he
  rw [getElem!_pos network.routers v.val v.isLt] at hlink
  obtain ⟨l, hl, hls⟩ := Array.any_eq_true'.mp hlink
  have hsl : l.sender = u.val := by simpa using hls
  have hlu : (⟨l.sender, sender_lt hl⟩ : Fin network.size) = u := Fin.ext hsl
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [Array.getElem?_eq_getElem (sender_lt hl)]
    exact congrArg (fun w : Fin network.size => some network.routers[w]) hlu
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  -- The sender's route, in its interface.
  obtain ⟨rb, hrb, hrbn, hrbs, hkeep⟩ := hQu
  have hPu : P u.val rb := (Every.ofKeepsP (hY u)).2.2.1 rb hrb (inBlock_iff.mpr hrbn)
  have hBu : Bmk (iface l.sender) rb := by
    rw [hsl]
    rcases hPu with h | ⟨_, h0⟩
    · exact h
    · rw [h0.1] at hrbs; cases hrbs
  -- The link delivers it (solver).
  obtain ⟨e, hexp, z, himp, hz, hznh⟩ :=
    through_of_triple (deliver_vc (mem_deliver v hl (by rw [hsl]; exact huv)) hrbn hBu)
  have hku : network.routers[u].config = configAt snapshot l.sender := by rw [config_eq, hsl]
  have hexp' : Bgp.exportRoute network.routers[u].config l.session.reverse rb = .ok (some e) := by
    rw [hku]; exact hexp
  have himp' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [config_eq v]; exact himp
  -- The sender sends it.
  have hlinks := (chk_parts v).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hap : l.session.reverse.additionalPaths = false := by
    have := Array.all_eq_true'.mp hlinks l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2
  obtain ⟨pu, hpu, _, _⟩ := bgp_some u
  have hYu : network.states Y l.sender = Y u := by rw [states_sender Y hl, hlu]
  have hexu : e ∈ xs := by
    rw [hYu] at hxs
    rcases hkeep with hact | hself
    · exact exports_mem hxs hpu hap hrb hact hexp'
    · exact exports_mem_self hxs hpu hap hrb (chk_parts u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hself hexp'
  -- The receiver has a candidate.
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    rw [index_eq, states_eq]
    unfold resolvedIn
    rw [hznh]
    simp [hQv.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexu z himp' hres
  have hyn : y.network = FatTree.dst := by
    have h1 := congrArg Prod.fst hyk
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network himp').1, (exportRoute_network hexp').1, hrbn]
  -- It selects a route.
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb
  have hbn' : b.network = FatTree.dst := by rw [hbn, hyn]
  have hBv : ∀ w ∈ st.bgpBest, w.network = FatTree.dst → Bmk (iface v.val) w := by
    intro w hw hwn
    rcases (Every.ofKeepsP hinv).2.2.1 w hw (inBlock_iff.mpr hwn) with h | ⟨h12, _⟩
    · exact h
    · exact absurd h12 hv12
  obtain ⟨hbs, hbm, hba, hbr⟩ := bmk_learned horig (hBv b hb hbn')
  -- It is active: its main RIB has no other routes for the destination than its best paths,
  -- all at distance 20 and metric 0.
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hol, hil, _, _, _, _, hbase, _⟩ := chk_parts v
  have hbase' : network.routers[v].base.all (outsideB block ·.network) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, index_eq] at hbase
    exact hbase.resolve_left hv12
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouterP v) hbase'
    (by rw [index_eq, states_eq]; exact hY v)
    (by intro l hl; simp only [Array.isEmpty_iff] at hol; rw [hol] at hl; simp at hl)
    (by intro l hl; simp only [Array.isEmpty_iff] at hil; rw [hil] at hl; simp at hl)
  have hex : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain
  simp only [hex] at hmain
  refine ⟨b, hb, hbn', hbs, Or.inl ?_⟩
  rw [hmain]
  apply isActive_mainRib
  refine mem_mainRib_of_least (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbr]⟩))
    hbr fun w hw hwn _ => ?_
  rcases Array.mem_append.mp hw with hw | hw
  · exact absurd (inBlock_iff.mpr (hwn.trans hbn')) (hoth w hw)
  · obtain ⟨_, hwm, hwa, _⟩ := bmk_learned horig (hBv w (Array.mem_filter.mp hw).1 (hwn.trans hbn'))
    simp [Rib.morePreferred, Rib.mainPreference, hwm, hwa, hbm, hba]

end FatTree.Open.K4.Sol
