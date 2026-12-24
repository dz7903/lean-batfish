import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Step

/-!
# The CB-graph, for any network that passes the checks

Stated for a network `N` that passes the computed checks of `Data.lean`, so that elaboration
never unfolds the model of the fat tree; `Solution.lean` instantiates it.

* Invariant: each router's tables keep the destination's block in `U v`, their routes are
  usable for forwarding, and the main RIB holds routing routes only.
* `Q v .base`: the next hops of `v`'s sessions resolve in its main RIB, and if `v` has a base
  route for the destination, its main RIB has a route for it.
* `Q v .has`: `v` selects a route of `U v` for the destination, which it exports.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open LeanBatfish.Reasoning

section
variable {N : Network}

/-- The invariant. -/
def Inv (N : Network) (v : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U v) x ∧ AllFwd x ∧ ∀ y ∈ x.main, y.nonRouting = false

/-- Router `v` in state `x` exports its best path `r`. -/
def keepB (N : Network) (v : Fin N.size) (r : Route) (x : RouterState) : Bool :=
  (N.routers[v].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive r

/-- The converged predicates. -/
def Q (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .base, x =>
    (∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (∀ c ∈ N.routers[v].base, blk c.network = true → ∃ y ∈ x.main, blk y.network = true)
  | .has, x => ∃ r ∈ x.bgpBest, blk r.network = true ∧ r ∈ U v ∧
    (r.nonRouting = false → 20 ≤ r.admin) ∧ keepB N v r x = true

theorem inv_empty (v : Fin N.size) : Inv N v {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes], by simp⟩

theorem states_lt (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

theorem states_fwd {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2.1
  · simp [AllFwd, Every, RouterState.routes]

/-- The facts the checks give about a router. -/
structure RouterFacts (N : Network) (vf : Fin N.size → Route → Bool) (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  block : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true
  fwd : fwdRouterB N.routers[i] = true
  base : baseOkB N.routers[i] = true
  admin : adminOkB N.routers[i] = true
  wan : wanOkB N.routers[i] = true
  role : (if i.val = e0 then originOkB N.routers[i] else otherOkB N.routers[i]) = true
  vf : ∀ x ∈ U i, blk x.network = true → vf i x = true

theorem routerFacts {vf : Fin N.size → Route → Bool} {i : Fin N.size}
    (h : routerOkB N vf i = true) : RouterFacts N vf i := by
  simp only [routerOkB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun x hx hb => ?_⟩
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h8
  rcases h8 x hx with h | h
  · rw [hb] at h; cases h
  · exact h

/-- Admissible inputs have next hops, are usable for forwarding, and bring nothing for the
destination in. -/
theorem open_nextHop {v : Fin N.size} {x : Input} (hx : FatTree.Open N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {v : Fin N.size} {x : Input} (hx : FatTree.Open N v x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem ext_rejects {r : Router} (hw : wanOkB r = true) (x : Input) : ExtRejects blk r x := by
  intro a _ e he y hy hyin
  have hmem := Array.mem_of_find?_eq_some he
  simp only [wanOkB, Array.all_eq_true'] at hw
  have hw := hw e hmem
  have hnet : a.2.network = FatTree.dst := by
    have := (importRoute_network hy).1
    simp only [InBlock, blk, decide_eq_true_eq] at hyin
    rw [← this, hyin]
  rw [← hnet] at hw
  exact importRoute_rejects hw hy

/-- The update of a router that passes the checks: it succeeds and keeps the invariant. -/
theorem update_facts {vf : Fin N.size → Route → Bool} (hstep : N.stepCheck = true)
    {v : Fin N.size} (hv : RouterFacts N vf v) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N w (Y w)) {x : Input} (hx : FatTree.Open N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st ∧
      Inv N v st := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hstep v Y x (open_nextHop hx)
  refine ⟨st, hst, hupd, ?_, ?_, ?_⟩
  · have := step_block' hst hv.block (by rw [hv.index, states_lt]; exact (hY v).1)
      (ext_rejects hv.wan x) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
      (fun l _ => states_keeps hY _)
    rwa [hv.index] at this
  · exact step_fwd hst hv.fwd (states_fwd hY) (open_fwd hx)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    intro y hy
    rw [hmain] at hy
    have := (Array.mem_filter.mp (mem_dedup hy)).1
    simpa using (Array.mem_filter.mp this).2

theorem facts_bgp {vf : Fin N.size → Route → Bool} {v : Fin N.size} (hv : RouterFacts N vf v) :
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      p.aggregates = #[] := by
  have h := hv.admin
  simp only [adminOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, _⟩, hb⟩, _⟩, _⟩ := h
  cases hp : N.routers[v].bgp with
  | none => rw [hp] at hb; cases hb
  | some p =>
    rw [hp] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hb
    exact ⟨p, rfl, hb.2, hb.1⟩

/-- The candidates' routing routes have distance at least 20. -/
theorem cands_admin {vf : Fin N.size → Route → Bool} {v : Fin N.size} (hv : RouterFacts N vf v)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers p X old oldMain input = .ok cands) :
    ∀ y ∈ cands, y.nonRouting = false → 20 ≤ y.admin := by
  have ha := hv.admin
  simp only [adminOkB, Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq,
    Array.isEmpty_iff] at ha
  obtain ⟨⟨⟨⟨hk, hann⟩, hb⟩, hext⟩, hlink⟩ := ha
  obtain ⟨p', hp', _, hagg⟩ := facts_bgp hv
  rw [hp] at hp'
  cases hp'
  exact bgpCandidates_admin h hk hann hagg hext hlink

/-- What the step's BGP RIB is. -/
theorem step_cands {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step N.routers X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p) :
    ∃ cands, r.bgpCandidates N.routers p X (X r.index) (Rib.ofRoutes (X r.index).main) input =
      .ok cands ∧ (st.bgp, st.bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  exact Router.bgpStep_cands hp hbgp

/-- After an update, the next hops of the sessions resolve. -/
theorem base_of_step {vf : Fin N.size → Route → Bool} {v : Fin N.size} (hv : RouterFacts N vf v)
    {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X input = .ok st) (hinv : Inv N v st) : Q N v .base st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain0⟩ := step_parts h
  obtain ⟨rs, hmain, hsub⟩ : ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ N.routers[v].base, c ∈ rs :=
    ⟨_, hmain0, fun c hc => by
      simp only [Array.mem_append, Array.mem_filter]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩
  have hb := hv.base
  simp only [baseOkB, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true',
    List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
  obtain ⟨hlinks, hbase⟩ := hb
  refine ⟨fun l hl => ?_, fun c hc hcb => ?_⟩
  · obtain ⟨c, hc, hnr, len, _, hlen⟩ := hlinks l hl
    have hcf : c ∈ rs.filter (!·.nonRouting) :=
      Array.mem_filter.mpr ⟨hsub c hc, by simp [hnr]⟩
    obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference) hcf
    have hy' : y ∈ mainRib _ := hy
    have hyf : y.nonForwarding = false := (AllFwd.tables hinv.2.1).1 y (hmain ▸ hy')
    rw [hmain]
    exact resolvable_mainRib hy' hyf len.isLt (by rw [hyn, hlen])
  · have hnr : c.nonRouting = false := by
      rcases hbase c hc with h | h
      · rw [hcb] at h; cases h
      · exact h
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network) ⟨c, hsub c hc, rfl, hnr⟩
    refine ⟨y, hmain ▸ hy, ?_⟩
    rw [hyn]; exact hcb

/-- After an update whose BGP candidates include a route for the destination, the router
selects an exportable route of `U` for it. -/
theorem has_of_cand {vf : Fin N.size → Route → Bool} {v : Fin N.size} (hv : RouterFacts N vf v)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) {input : Input} {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) input = .ok st) (hinv : Inv N v st)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[v].index)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) input = .ok cands)
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp cands)
    (hcand : ∃ c ∈ cands, blk c.network = true) : Q N v .has st := by
  obtain ⟨c, hc', hcb⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hc'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := by rw [← hsel]
  have hb' : b ∈ st.bgpBest := hbest ▸ hb
  have hbblk : blk b.network = true := hbn ▸ hcb
  have hkeeps := Every.ofKeeps hinv.1
  have hbU : b ∈ U v := hkeeps.2.2.1 b hb' hbblk
  have hadm := cands_admin hv hp hc b (mem_selectBgp (Or.inr hb))
  have hrole := hv.role
  have hidx := hv.index
  by_cases he : v.val = e0
  · rw [if_pos he] at hrole
    simp only [originOkB, hp, hidx, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true,
      Bool.not_eq_true'] at hrole
    refine ⟨b, hb', hbblk, hbU, hadm, ?_⟩
    rcases hrole.2 b hbU with (h1 | h1) | h1
    · rw [hbblk] at h1; cases h1
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
      have := hadm h1.1; omega
    · simp only [keepB, Bool.or_eq_true]
      exact Or.inl (by simpa using h1)
  · rw [if_neg he] at hrole
    simp only [otherOkB, hidx, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hrole
    obtain ⟨hbase, hUok⟩ := hrole
    have hbnr : b.nonRouting = false := by
      rcases hUok b hbU with h1 | h1
      · rw [hbblk] at h1; cases h1
      · exact h1.1
    have hbase' : N.routers[v].base.all (outsideB blk ·.network) = true := by
      simp only [Array.all_eq_true']; exact hbase
    obtain ⟨others, hout, hmain⟩ := step_main_block h hv.block hbase'
      (by rw [hidx, states_lt]; exact (hY v).1) (fun l _ => states_keeps hY _)
      (fun l _ => states_keeps hY _)
    obtain ⟨p', hp', hmp, _⟩ := facts_bgp hv
    rw [hp] at hp'; cases hp'
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp [hmp]
    simp only [hp, hexp] at hmain
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      (p := b.network) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩),
        rfl, hbnr⟩
    have hyblk : blk y.network = true := hyn ▸ hbblk
    have hy' : y ∈ st.bgpBest := by
      rcases Array.mem_append.mp (mem_mainRib hy) with h1 | h1
      · exact absurd hyblk (hout y h1)
      · exact (Array.mem_filter.mp h1).1
    have hyU : y ∈ U v := hkeeps.2.2.1 y hy' hyblk
    refine ⟨y, hy', hyblk, hyU, fun _ => ?_, ?_⟩
    · rcases hUok y hyU with h1 | h1
      · rw [hyblk] at h1; cases h1
      · exact h1.2
    · simp only [keepB, Bool.or_eq_true]
      right
      rw [hmain]
      exact isActive_mainRib hy

/-- The root at the origin: once its main RIB has its own route for the destination, it selects
the route it redistributes. -/
theorem origin_has {vf : Fin N.size → Route → Bool} (hstep : N.stepCheck = true)
    {v : Fin N.size} (hv : RouterFacts N vf v) (he : v.val = e0)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) {x : Input}
    (hx : FatTree.Open N v x) (hown : Q N v .base (Y v)) : Q N v .has (N.system.update v Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_facts hstep hv hY hx
  rw [hupd]
  obtain ⟨p, hp, _, _⟩ := facts_bgp hv
  obtain ⟨cands, hc, hsel⟩ := step_cands hst hp
  refine has_of_cand hv hY hst hinv hp hc hsel ?_
  have hrole := hv.role
  have hidx := hv.index
  rw [if_pos he] at hrole
  simp only [originOkB, hp, hidx, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', Array.any_eq_true'] at hrole
  obtain ⟨⟨⟨c0, hc0, hc0b⟩, hred⟩, _⟩ := hrole
  obtain ⟨y, hy, hyb⟩ := hown.2 c0 hc0 hc0b
  have hyU : y ∈ U v := (Every.ofKeeps (hY v).1).1 y hy hyb
  have hynr : y.nonRouting = false := (hY v).2.2 y hy
  rcases hred y hyU with (h1 | h1) | h1
  · rw [hyb] at h1; cases h1
  · rw [hynr] at h1; cases h1
  · simp only [List.any_eq_true] at h1
    obtain ⟨⟨name, mech⟩, hnm, h1⟩ := h1
    simp only [] at h1
    split at h1
    · rename_i pol hpol
      split at h1
      · rename_i y' hy'
        obtain ⟨c, hc', hcn⟩ := bgpCandidates_originated hc hnm hpol
          (by rw [hidx, states_lt]; exact hy) hy'
        exact ⟨c, hc', hcn ▸ h1⟩
      · cases h1
    · cases h1

/-- An edge: once the neighbor selects a route of its `U` for the destination and exports it,
and the next hops resolve, the router selects a route for it. -/
theorem edge_has {vf : Fin N.size → Route → Bool} (hstep : N.stepCheck = true)
    {e : Edge N.size Idx} (heok : edgeOkB N e = true) (hvs : RouterFacts N vf e.src)
    (hvd : RouterFacts N vf e.dst) {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w))
    {x : Input} (hx : FatTree.Open N e.dst x) (hsrc : Q N e.src .has (Y e.src))
    (hown : Q N e.dst .base (Y e.dst)) : Q N e.dst .has (N.system.update e.dst Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_facts hstep hvd hY hx
  rw [hupd]
  obtain ⟨p, hp, _, _⟩ := facts_bgp hvd
  obtain ⟨cands, hc, hsel⟩ := step_cands hst hp
  refine has_of_cand hvd hY hst hinv hp hc hsel ?_
  simp only [edgeOkB, Bool.and_eq_true, Array.any_eq_true', beq_iff_eq] at heok
  obtain ⟨_, l, hl, hls, hlink⟩ := heok
  obtain ⟨r, hr, hrb, hrU, hradm, hrkeep⟩ := hsrc
  simp only [linkOkB, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true',
    Bool.or_eq_true] at hlink
  obtain ⟨hap, hlink⟩ := hlink
  have hrl := hlink r (by rw [hls]; exact hrU)
  rcases hrl with (h1 | h1) | h1
  · rw [hrb] at h1; cases h1
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    have := hradm h1.1; omega
  split at h1
  · rename_i e' he'
    split at h1
    · rename_i z hz
      simp only [Bool.and_eq_true] at h1
      obtain ⟨hnh, hzb⟩ := h1
      have hk : N.routers[l.sender]? = some N.routers[e.src] := by
        rw [hls]; simp
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
      obtain ⟨ps, hps, _, _⟩ := facts_bgp hvs
      have hX : N.states Y l.sender = Y e.src := by rw [hls, states_lt]
      rw [hX] at hxs
      have hmem : e' ∈ xs := exports_mem' hxs hps hap hr (by
        simp only [keepB, Bool.or_eq_true] at hrkeep
        simp only [Bool.or_eq_true]
        rcases hrkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h) he'
      have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[e.dst].index).main) z = true := by
        unfold resolvedIn
        split
        · rename_i nh hnh'
          rw [hnh'] at hnh
          simp only [beq_iff_eq] at hnh
          subst hnh
          rw [hvd.index, states_lt]
          simp [hown.1 l hl]
        · rfl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hX]; exact hxs) e' hmem
        z hz hres
      refine ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this]; exact hzb
    · cases h1
  · cases h1

/-- The roots: every router reaches `base` alone; the origin reaches `has` from its `base`. -/
def RootOk (N : Network) (r : Root N.size Idx) : Prop :=
  (r.own = [] ∧ r.concl = .base) ∨ (r.router.val = e0 ∧ r.own = [.base] ∧ r.concl = .has)

/-- **The CB-graph** of a network that passes the checks. -/
def graph (N : Network) (vf : Fin N.size → Route → Bool) (hstep : N.stepCheck = true)
    (hrouter : ∀ i, routerOkB N vf i = true) (R : List (Root N.size Idx))
    (E : List (Edge N.size Idx)) (hR : ∀ r ∈ R, RootOk N r) (hE : ∀ e ∈ E, edgeOkB N e = true) :
    SystemCBGraph N.system (FatTree.Open N) Idx ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := R
  edges := E
  edge_ne e he := by
    have h := hE e he
    simp only [edgeOkB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.2
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, _, hupd, hinv⟩ := update_facts hstep (routerFacts (hrouter v)) hY hx
    show Inv N v (N.system.update v Y x)
    rw [hupd]; exact hinv
  root_update r hr Y x hx hY hown := by
    have hv := routerFacts (hrouter r.router)
    rcases hR r hr with ⟨_, hc⟩ | ⟨he, ho, hc⟩
    · rw [hc]
      obtain ⟨st, hst, hupd, hinv⟩ := update_facts hstep hv hY hx
      show Q N r.router .base (N.system.update r.router Y x)
      rw [hupd]
      exact base_of_step hv hst hinv
    · rw [hc]
      exact origin_has hstep hv he hY hx (hown .base (by rw [ho]; simp))
  edge_update e he Y x hx hY hprem hown := by
    have h := hE e he
    have h' := h
    simp only [edgeOkB, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨⟨hp, ho⟩, hc⟩, _⟩, _⟩, _⟩ := h'
    rw [hc]
    rw [hp] at hprem
    exact edge_has hstep h (routerFacts (hrouter e.src)) (routerFacts (hrouter e.dst)) hY hx hprem
      (hown .base (by rw [ho]; simp))

/-- Eventual stability of any requirement that follows from the invariant and `has` at every
router, by the CB-graph theorem. -/
theorem stable (N : Network) (vf : Fin N.size → Route → Bool) (hstep : N.stepCheck = true)
    (hrouter : ∀ i, routerOkB N vf i = true) (R : List (Root N.size Idx))
    (E : List (Edge N.size Idx)) (hR : ∀ r ∈ R, RootOk N r) (hE : ∀ e ∈ E, edgeOkB N e = true)
    (hconn : ∀ v, Connected R E v .has) (φ : (Fin N.size → RouterState) → Prop)
    (hφ : ∀ Y : Fin N.size → RouterState, (∀ v, Inv N v (Y v)) → (∀ v, Q N v .has (Y v)) → φ Y) :
    N.system.EventuallyStable (FatTree.Open N) N.init φ := by
  haveI : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)
  exact (graph N vf hstep hrouter R E hR hE).eventuallyStable (X := N.init)
    (fun v => inv_empty v) ((List.finRange N.size).map (·, Idx.has))
    (fun f hf => by
      simp only [List.mem_map, List.mem_finRange, true_and] at hf
      obtain ⟨v, rfl⟩ := hf
      exact hconn v)
    φ (fun Y hY hQ => hφ Y hY (fun v => hQ (v, .has) (by simp)))

end

end FatTree.Open.K12.Trial
