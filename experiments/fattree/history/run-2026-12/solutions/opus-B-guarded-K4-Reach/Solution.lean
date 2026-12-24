import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# R for the fat tree with 4 pods, policy `guarded`, by a converges-before graph

The CB-graph (`cbGraph`) has, for each router `v`, the invariant `Inv v` (its routes for the
destination are among `U v`, and all its routes are usable for forwarding) and three
predicates (`Q v`):

* `0`: the next hops of the routes of `U v` resolve in its main RIB (a CB-root at every
  router: its connected routes);
* `2`: its main RIB has a routing route for the destination (a CB-root at `edge0_0`);
* `1`: it selects a BGP route for the destination that its export keeps (a CB-root at
  `edge0_0` from `2`, and a CB-edge from each neighbor that passes it on, from `0`).

The theorem follows from `SystemCBGraph.eventuallyStable`, with the predicates `1` of all
routers as targets.
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open LeanBatfish.Reasoning

/-! ## The invariant and the predicates -/

def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x ∧ AllFwd x

def Q (v : Fin network.size) : Nat → RouterState → Prop
  | 0, x => ∀ u ∈ U v.val, blk u.network = true → resolvedIn (Rib.ofRoutes x.main) u = true
  | 1, x => ∃ r ∈ x.bgpBest, r.network = dst ∧ lowAdmin r = false ∧ keepOk x r = true
  | 2, x => ∃ m ∈ x.main, blk m.network = true ∧ m.nonRouting = false
  | _, _ => False

/-! ## Basic facts -/

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by simp [blk]

theorem routerAll {f : Router → Bool} (h : network.routers.all f = true) (v : Fin network.size) :
    f network.routers[v] = true :=
  (Array.all_eq_true'.mp h) _ (Array.getElem_mem _)

theorem index_eq (v : Fin network.size) : network.routers[v].index = v.val := by
  have := List.all_eq_true.mp index_ok v (List.mem_finRange v)
  simpa using this

theorem getElem?_eq (v : Fin network.size) : network.routers[v.val]? = some network.routers[v] := by
  simp

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

theorem keeps_states {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact (hY ⟨k, h⟩).1
  · exact keepsBlock_empty

theorem allFwd_empty : AllFwd {} := by
  intro y hy
  simp [RouterState.routes] at hy

theorem fwd_states {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact (hY ⟨k, h⟩).2
  · exact allFwd_empty

theorem quiet_nh {v : Fin network.size} {x : Input} (hx : Quiet network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  simp only [Quiet] at hx
  subst hx
  simp at ha

/-- An update is a step, which never fails. -/
theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) {x : Input}
    (hx : Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (quiet_nh hx)

/-- A step keeps the invariant. -/
theorem inv_step {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    Inv v st := by
  simp only [Quiet] at hx
  subst hx
  have hidx := index_eq v
  refine ⟨?_, ?_⟩
  · have := step_block (U := U) (menu := fun _ _ => #[]) hst (routerAll block_ok v)
      (by rw [hidx]; exact keeps_states hY _) (by simp)
      (fun _ _ => keeps_states hY _) (fun _ _ => keeps_states hY _) (fun _ _ => keeps_states hY _)
    rwa [hidx] at this
  · exact step_fwd hst (routerAll fwd_ok v) (fwd_states hY) (by simp)

theorem resolve_at (v : Fin network.size) {u : Route} (hu : u ∈ U v.val) (hb : blk u.network = true) :
    resolveRouteB network.routers[v] u = true := by
  have h := List.all_eq_true.mp resolve_ok v.val (List.mem_range.mpr v.isLt)
  simp only [resolveOkB, getElem?_eq] at h
  have := Array.all_eq_true'.mp h u hu
  simpa [hb] using this

/-! ## The CB-roots -/

/-- Predicate `0`: after any update, the next hops of `U v` resolve. -/
theorem root0 {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hinv : Inv v st) : Q v 0 st := by
  intro u hu hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hres := resolve_at v hu hb
  unfold resolvedIn
  unfold resolveRouteB at hres
  split
  · rename_i nh hnh
    simp only [hnh] at hres
    simp only [Bool.or_eq_true, beq_iff_eq, Array.any_eq_true', Bool.and_eq_true,
      Bool.not_eq_true'] at hres
    rcases hres with hagg | ⟨c, hc, hcnr, hcnet⟩
    · simp [hagg]
    · have hcnet' : c.network = Prefix.make nh c.network.len := by simpa using hcnet
      obtain ⟨m, hm, hmnet⟩ : ∃ m ∈ st.main, m.network = c.network := by
        rw [hmain]; exact mainRib_nonempty ⟨c, by (repeat apply Array.mem_append_left); exact hc, rfl, hcnr⟩
      have hf : m.nonForwarding = false := (AllFwd.tables hinv.2).1 m hm
      rw [hmain] at hm ⊢
      rw [resolvable_mainRib hm hf c.network.len.isLt (hmnet.trans hcnet')]
      simp
  · rfl

/-- What `routerOkB` says of each router. -/
theorem router_facts (v : Fin network.size) :
    ∃ p, network.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
      (Bgp.ribSettings p).multipath = false ∧ network.routers[v].config.keepsAdmin = true ∧
      network.routers[v].announcements = #[] ∧ network.routers[v].externalPeers = #[] ∧
      network.routers[v].ospfLinks = #[] ∧ network.routers[v].isisLinks = #[] ∧
      ∀ l ∈ network.routers[v].bgpLinks,
        20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) := by
  have h := routerAll router_ok v
  unfold routerOkB at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', Array.all_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hka, hann⟩, hext⟩, hospf⟩, hisis⟩, hagg, hmp⟩, hl⟩ := h
    exact ⟨p, hp, hagg, hmp, hka, hann, hext, hospf, hisis, hl⟩
  · simp at h

/-- Candidates of the BGP RIB have the distance of eBGP, or are not routing routes. -/
theorem cands_lowAdmin (v : Fin network.size) {p : BgpProcess} (hp : network.routers[v].bgp = some p) {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) : lowAdmin y = false := by
  obtain ⟨p', hp', hagg, _, hka, hann, hext, _, _, hl⟩ := router_facts v
  rw [hp] at hp'
  cases hp'
  have := bgpCandidates_admin (m := 20) hc hka hann hagg
    (fun e he => by
      have he' : e ∈ network.routers[v].externalPeers := he
      rw [hext] at he'; simp at he') hl y hy
  unfold lowAdmin
  cases hnr : y.nonRouting
  · have := this hnr; simp; omega
  · simp

/-- What `originOkB` says of `edge0_0`. -/
theorem origin_facts :
    (∃ c ∈ network.routers[origin].base, blk c.network = true ∧ c.nonRouting = false) ∧
    ∃ p, network.routers[origin].bgp = some p ∧
      ∀ u ∈ U originIdx, originRouteB network.routers[origin] p u = true := by
  have h := origin_ok
  unfold originOkB at h
  rw [show network.routers[originIdx]? = some network.routers[origin] from getElem?_eq origin] at h
  simp only [Bool.and_eq_true, Array.any_eq_true'] at h
  obtain ⟨⟨c, hc, hcb⟩, h⟩ := h
  simp only [Bool.not_eq_true'] at hcb
  refine ⟨⟨c, hc, hcb⟩, ?_⟩
  split at h
  · rename_i p hp
    exact ⟨p, hp, Array.all_eq_true'.mp h⟩
  · cases h

theorem old_eq (v : Fin network.size) (Y : Fin network.size → RouterState) :
    network.states Y network.routers[v].index = Y v := by
  rw [index_eq, states_eq]

/-- Predicate `2` at `edge0_0`: after any update, its main RIB has its connected route's
prefix. -/
theorem root2 {Y : Fin network.size → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[origin].step network.routers (network.states Y) x = .ok st) :
    Q origin 2 st := by
  obtain ⟨⟨c, hc, hcb, hcnr⟩, _⟩ := origin_facts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨m, hm, hmn⟩ : ∃ m ∈ st.main, m.network = c.network := by
    rw [hmain]; exact mainRib_nonempty ⟨c, by (repeat apply Array.mem_append_left); exact hc, rfl, hcnr⟩
  refine ⟨m, hm, hmn ▸ hcb, ?_⟩
  rw [hmain] at hm
  exact mainRib_nonRouting hm

/-- Predicate `1` at `edge0_0`, from its predicate `2`: it originates the destination in BGP. -/
theorem root1 {Y : Fin network.size → RouterState} {x : Input} (hx : Quiet network origin x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q origin 2 (Y origin)) {st : RouterState}
    (hst : network.routers[origin].step network.routers (network.states Y) x = .ok st) :
    Q origin 1 st := by
  obtain ⟨_, p, hp, hU⟩ := origin_facts
  obtain ⟨m, hm, hmb, hmnr⟩ := hown
  have hmU : m ∈ U originIdx := (Every.ofKeeps (hY origin).1).1 m hm hmb
  have hr := hU m hmU
  simp only [originRouteB, hmb, hmnr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hr
  obtain ⟨np, hnp, hred⟩ := List.any_eq_true.mp hr.1
  split at hred
  case h_2 => cases hred
  rename_i pol hpol
  unfold okSomeB at hred
  split at hred
  case h_2 => cases hred
  rename_i y hy
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  rw [old_eq] at hcands heq
  obtain ⟨z, hz, hzn⟩ := bgpCandidates_originated hcands hnp hpol hm hy
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y origin).main) (old := (Y origin).bgp) hz
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y origin).main)
      (Y origin).bgp cands).2 := congrArg Prod.snd heq
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hlow := cands_lowAdmin origin hp hcands hbc
  have hbdst : b.network = dst := by
    rw [hbn, hzn, redistribute_network hy]; exact blk_iff.mp hmb
  rw [← hbest] at hb
  have hinv := inv_step hx hY hst
  have hbU : b ∈ U originIdx := (Every.ofKeeps hinv.1).2.2.1 b hb (blk_iff.mpr hbdst)
  have hr' := hU b hbU
  simp only [originRouteB, blk_iff.mpr hbdst, hlow, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at hr'
  exact ⟨b, hb, hbdst, hlow, by simp [keepOk, hr'.2]⟩

/-! ## The CB-edges -/

theorem exposed_best {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

/-- What `edgeOkB` says of link `l` from router `s` to router `v`. -/
theorem edge_facts {v s : Fin network.size} {l : BgpLink} (hs : l.sender = s.val)
    (hok : edgeOkB v.val l = true) :
    network.routers[s].config.exportBgpFromBgpRib = true ∧
    l.session.reverse.additionalPaths = false ∧
    network.routers[v].base.all (outsideB blk ·.network) = true ∧
    (∀ u ∈ U v.val, blk u.network = true → u.nonRouting = false) ∧
    ∀ r ∈ U s.val, blk r.network = true → lowAdmin r = false →
      passB network.routers[s] network.routers[v] l v.val r = true := by
  unfold edgeOkB at hok
  rw [hs, getElem?_eq s, getElem?_eq v] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨hexp, _⟩, hap⟩, hbase⟩, hnr⟩, hpass⟩ := hok
  have hnr := Array.all_eq_true'.mp hnr
  have hpass := Array.all_eq_true'.mp hpass
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hnr hpass
  refine ⟨hexp, hap, hbase, ?_, ?_⟩
  · intro u hu hb
    rcases hnr u hu with h | h
    · simp [hb] at h
    · simpa using h
  · intro r hr hb hlow
    rcases hpass r hr with (h | h) | h
    · simp [hb] at h
    · simp [hlow] at h
    · exact h

/-- **A CB-edge**: once router `s` selects an exportable route for the destination, router `v`,
whose next hops resolve, selects one after its next update. -/
theorem edge1 {v s : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hs : l.sender = s.val) (hok : edgeOkB v.val l = true)
    {Y : Fin network.size → RouterState} {x : Input} (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Q s 1 (Y s)) (hres : Q v 0 (Y v)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    Q v 1 st := by
  obtain ⟨hexp, hap, hbase, hnrU, hpass⟩ := edge_facts hs hok
  obtain ⟨r, hr, hrdst, hrlow, hkeep⟩ := hsrc
  have hrb : blk r.network = true := blk_iff.mpr hrdst
  have hrU : r ∈ U s.val := (Every.ofKeeps (hY s).1).2.2.1 r hr hrb
  have hp := hpass r hrU hrb hrlow
  unfold passB at hp
  split at hp
  case h_2 => cases hp
  rename_i e he
  split at hp
  case h_2 => cases hp
  rename_i z hz
  simp only [Bool.and_eq_true, Array.contains_iff_mem] at hp
  obtain ⟨hzb, hzU⟩ := hp
  obtain ⟨pv, hpv, _, hmp, _, _, _, hospf, hisis, _⟩ := router_facts v
  obtain ⟨ps, hps, _⟩ := router_facts s
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hpv hbgp
  rw [old_eq] at hcands heq
  have hk : network.routers[l.sender]? = some network.routers[s] := by rw [hs]; exact getElem?_eq s
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [hs, states_eq] at hxs
  have hex : e ∈ xs := by
    refine exports_mem' hxs hps hap hr ?_ he
    simp only [keepOk, selfB, Bool.or_eq_true] at hkeep
    have hexp' : network.routers[s.val].config.exportBgpFromBgpRib = true := hexp
    rcases hkeep with h | h <;> simp [hexp', h]
  have hzres := hres z hzU hzb
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hs, states_eq]; exact hxs)
    e hex z hz hzres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pv)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings pv) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := congrArg Prod.snd heq
  have hbdst : b.network = dst := by
    rw [hbn, show y.network = z.network from congrArg Prod.fst hyk]; exact blk_iff.mp hzb
  rw [← hbest] at hb
  have hinv := inv_step hx hY hst
  have hbU : b ∈ U v.val := (Every.ofKeeps hinv.1).2.2.1 b hb (blk_iff.mpr hbdst)
  have hbnr := hnrU b hbU (blk_iff.mpr hbdst)
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst (routerAll block_ok v) hbase
    (by rw [old_eq, index_eq]; exact (hY v).1)
    (by intro l hl; rw [hospf] at hl; simp at hl) (by intro l hl; rw [hisis] at hl; simp at hl)
  simp only [hpv, exposed_best hmp] at hmain
  obtain ⟨m, hm, hmn⟩ : ∃ m ∈ st.main, m.network = b.network := by
    rw [hmain]
    exact mainRib_nonempty ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩),
      rfl, hbnr⟩
  have hmb : m ∈ st.bgpBest := by
    have hm' := hm
    rw [hmain] at hm'
    rcases Array.mem_append.mp (mem_mainRib hm') with h | h
    · exact absurd (show blk m.network = true from blk_iff.mpr (hmn.trans hbdst)) (hothers m h)
    · exact (Array.mem_filter.mp h).1
  have hmc : m ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hmb))
  refine ⟨m, hmb, hmn.trans hbdst, cands_lowAdmin v hpv hcands hmc, ?_⟩
  have hact : (Rib.ofRoutes st.main).isActive m = true := by
    rw [hmain] at hm ⊢; exact isActive_mainRib hm
  simp [keepOk, hact]

/-! ## The CB-graph -/

theorem edge_mem {e : Edge network.size Nat} (he : e ∈ cbEdges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧ edgeOkB e.dst.val l = true ∧
      e.prem = 1 ∧ e.own = [0] ∧ e.concl = 1 := by
  simp only [cbEdges, edgesFor, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, h⟩ := he
  split at h
  · split at h
    · rename_i hs hok
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨l, hl, rfl, hok, rfl, rfl, rfl⟩
    · cases h
  · cases h

theorem avoiding_nil {α : Type} (links : α → List (Fin network.size × Fin network.size))
    (l : List α) : avoiding links [] l = l := by
  simp [avoiding]

def cbGraph : SystemCBGraph network.system (Quiet network) Nat {} where
  Inv := Inv
  Q := Q
  roots := cbRoots
  edges := cbEdges
  edge_ne e he := by
    have := List.all_eq_true.mp edges_ne_ok e he
    simpa using this
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := update_step v Y hx
    rw [heq]
    exact inv_step hx hY hst
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, heq⟩ := update_step r.router Y hx
    rw [heq]
    simp only [cbRoots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact root0 hst (inv_step hx hY hst)
    · exact root2 hst
    · exact root1 hx hY (hown 2 (by simp)) hst
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨st, hst, heq⟩ := update_step e.dst Y hx
    rw [heq]
    obtain ⟨l, hl, hs, hok, hp, ho, hc⟩ := edge_mem he
    rw [hp] at hprem
    rw [ho] at hown
    rw [hc]
    exact edge1 hl hs hok hx hY hprem (hown 0 (by simp)) hst

theorem connected_targets :
    ∀ f ∈ targets, Connected cbGraph.roots cbGraph.edges f.1 f.2 := by
  intro f hf
  have h := List.all_eq_true.mp chains_ok f hf
  have := connected_of_chainsOk (F := []) h [] (Nat.le_refl _) (by simp)
  rwa [avoiding_nil, avoiding_nil] at this

end FatTree.Guarded.K4.Trial

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine Trial.cbGraph.eventuallyStable (fun v => Trial.cbGraph.inv_empty v) Trial.targets
    Trial.connected_targets _ ?_
  intro Y _ hQ i
  obtain ⟨r, hr, hrn, _⟩ := hQ (i, 1) (by simp [Trial.targets])
  exact ⟨r, hr, hrn⟩

end FatTree.Guarded.K4
