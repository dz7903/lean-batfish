import experiments.fattree.runs.trial.Table
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.VF

/-!
# The converges-before graph

* The invariant of router `v`: it keeps the destination in its interface
  (`KeepsBlockP block (P v)`).
* Two converged predicates per router: `conn`, its main RIB has its connected routes (so that
  the next hops of its neighbors resolve); `best`, it has a best path for the destination, active
  in its main RIB (for `edge0_0`, one that is not its connected route, so that it exports it).
* CB-roots: every router reaches `conn`; `edge0_0` reaches `best` from its own `conn`.
* CB-edges: over each link that delivers the destination (`Deliver`), a router reaches `best`
  from its neighbor's `best` and its own `conn`.

The conditions of the links are hypotheses here (`hvc`), proved by the solver in `Links.lean`.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph Std.WP

/-- The interfaces, by router index. -/
abbrev P (v : Nat) : Route → Prop := Iface (roleOf v)

/-- No announcements from outside. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

/-- The converged predicates of a router. -/
inductive Idx
  | conn
  | best
  deriving DecidableEq, Repr, Hashable

/-- `Deliver`, by computation. -/
def deliverB : Label → Bool
  | (.origin, .aggr0 _, false) => true
  | (.aggr0 _, .edge0, false) => true
  | (.aggr0 _, .core _, false) => true
  | (.core _, .aggrP _, false) => true
  | (.aggrP _, .edgeP _, false) => true
  | _ => false

theorem deliver_of {κ : Label} (h : deliverB κ = true) : Deliver κ := by
  unfold deliverB at h
  split at h <;> first | (simp [Deliver]; done) | cases h

theorem not_origin_of_deliver {κ : Label} (h : deliverB κ = true) : κ.2.1 ≠ .origin := by
  unfold deliverB at h
  split at h <;> first | (simp; done) | cases h

section
variable (N : Network)

/-- The converged predicates. -/
def QN (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => (∃ rs, x.main = mainRib rs) ∧ ∀ c ∈ N.routers[v].base, c.admin = 0 → c.metric = 0 →
      c.nonRouting = false → c ∈ x.main
  | .best, x => ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧
      (if v.val = 108 then b.protocol ≠ .connected else (Rib.ofRoutes x.main).isActive b = true)

/-- The CB-roots. -/
def rootsN (o : Fin N.size) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := o, own := [.conn], concl := .best }]

/-- The CB-edge over a link, if it delivers. -/
def edgeOf (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Idx) :=
  if h : l.sender < N.size then
    if deliverB (roleOf l.sender, roleOf v.val, false) then
      some { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best }
    else none
  else none

/-- The CB-edges. -/
def edgesN : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap (edgeOf N v)

/-- The predicates the requirement needs: `best` at every edge router. -/
def targetsN : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => FatTree.tier (FatTree.hostOf N i) == some 0).map (·, .best)

/-- Chains for the targets, found by search (checked by `chainsOk`). -/
def certN (o : Fin N.size) (f : Fin N.size × Idx) : List Chain :=
  findChains (rootsN N o) (edgesN N) 6 f.1 f.2

/-- The check of the certificates, and that CB-edges link distinct routers. -/
def graphOkN (o : Fin N.size) : Bool :=
  (targetsN N).all (fun f => chainsOk (rootsN N o) (edgesN N) 5 f.1 f.2 (certN N o f)) &&
  (edgesN N).all fun e => e.src != e.dst

end

abbrev Q := QN network
abbrev roots := rootsN network originIdx
abbrev edges := edgesN network
abbrev targets := targetsN network

def graphOk : Bool := graphOkN network originIdx

/-! ## Facts checked by computation -/

theorem routersOk_eq : routersOk = true := by native_decide
theorem originOk_eq : originOk = true := by native_decide
theorem configsOk_eq : configsOk = true := by native_decide
theorem stepCheck_eq : network.stepCheck = true := by native_decide
theorem graphOk_eq : graphOk = true := by native_decide
theorem allStrsOk_eq : allStrsOk = true := by native_decide

set_option maxRecDepth 100000

theorem router_facts_gen (N : Network) (h : routersOkN N = true) (v : Fin N.size) :
    N.routers[v].index = v.val ∧ routerOk N.routers[v] = true := by
  unfold routersOkN at h
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  simpa using this

/-- Router `v`. -/
def rtN (N : Network) (v : Fin N.size) : Router := N.routers[v]
abbrev rt := rtN network

theorem router_facts (v : Fin network.size) :
    (rt v).index = v.val ∧ routerOk (rt v) = true :=
  router_facts_gen network routersOk_eq v

theorem config_eq_gen (S : Snapshot) (N : Network) (hN : N = Network.ofSnapshot S)
    (h : configsOkN N S = true) (v : Fin N.size) : N.routers[v].config = configAt S v.val := by
  unfold configsOkN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hv := List.all_eq_true.mp h.2 v (List.mem_finRange v)
  have hlt : v.val < S.configs.size := h.1 ▸ v.isLt
  simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hv
  have hmem : N.routers[v].config ∈ S.configs := by
    subst hN; exact config_mem_of_ofSnapshot S v
  rw [config_eq_of_hostname S hmem hlt hv.1 hv.2, configAt_eq, getElem!_pos S.configs v.val hlt]

theorem config_eq (v : Fin network.size) : (rt v).config = configAt snapshot v.val :=
  config_eq_gen snapshot network rfl configsOk_eq v

/-! ## Interfaces -/

theorem iface_generated {ρ : Role} {x : Route} (h : Iface ρ x) : x.generated = false := by
  cases ρ <;> simp_all [Iface]

theorem iface_bgp {ρ : Role} {x : Route} (hρ : ρ ≠ .origin) (h : Iface ρ x) :
    x.bgp.isSome = true := by
  cases ρ <;> simp_all [Iface]

theorem iface_nonRouting {ρ : Role} {x : Route} (hρ : ρ ≠ .origin) (h : Iface ρ x) :
    x.nonRouting = false := by
  cases ρ <;> simp_all [Iface]

/-- The table of all the links. -/
abbrev T : LinkTable Label := tableOf fun _ => true

/-- The link of router `r` over `l`, in the table. -/
def specOf (r : Router) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := r.index, session := l.session
    label := (roleOf l.sender, roleOf r.index, false) }

/-- The same, for the main-RIB routes `edge0_0` exports. -/
def specMainOf (r : Router) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := r.index, session := l.session, main := true
    label := (roleOf l.sender, roleOf r.index, true) }

theorem spec_mem {r : Router} (hr : r ∈ network.routers) {l : BgpLink} (hl : l ∈ r.bgpLinks) :
    specOf r l ∈ T.links ∧ (roleOf l.sender = .origin → specMainOf r l ∈ T.links) := by
  simp only [T, tableOf, linkSpecs, List.mem_flatMap, Array.mem_toList_iff]
  constructor
  · refine ⟨r, hr, ?_⟩
    simp only [↓reduceIte]
    refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
    split <;> simp [specOf]
  · intro ho
    refine ⟨r, hr, ?_⟩
    simp only [↓reduceIte]
    refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
    simp [ho, specMainOf]

/-- A triple with a weaker postcondition and any errors. -/
theorem triple_weak {α : Type} {x : EvalM α} {Q R : α → Prop} {E : String → Prop}
    (ht : Std.WP.Triple x True Q E) (hQR : ∀ a, Q a → R a) :
    Std.WP.Triple x True R (fun _ => True) := by
  cases x with
  | ok a => exact Std.WP.Triple.iff.mpr fun _ => hQR a (Std.WP.Triple.iff.mp ht trivial)
  | error m => exact Std.WP.Triple.iff.mpr fun _ => trivial

theorem block_iff {x : Route} : InBlock block x ↔ x.network = FatTree.dst := by
  simp [InBlock, block]

theorem rt_mem (v : Fin network.size) : rt v ∈ network.routers := Array.getElem_mem _

theorem rt_of_getElem? {i : Nat} {k : Router} (hk : network.routers[i]? = some k) :
    ∃ h : i < network.size, rt ⟨i, h⟩ = k := by
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  exact ⟨h, rfl⟩

/-- **What a link carries stays within the receiver's interface**, from the solver's
conditions of the links. -/
theorem send_ok (hvc : ∀ l ∈ T.links, T.Vc l) (v : Fin network.size) :
    ∀ l ∈ (rt v).bgpLinks, ∀ k, network.routers[l.sender]? = some k → ∀ x, P l.sender x →
      InBlock block x → SendFitsP block (P (rt v).index) k l.session.reverse (rt v).config
        l.session x := by
  intro l hl k hk x hx hin
  obtain ⟨hs, hsm⟩ := spec_mem (rt_mem v) hl
  obtain ⟨hlt, rfl⟩ := rt_of_getElem? hk
  have hkc := config_eq ⟨l.sender, hlt⟩
  have hnet : x.network = FatTree.dst := block_iff.mp hin
  have hidx := (router_facts v).1
  rw [config_eq v]
  apply LeanBatfish.Smt.sendFitsP_of_main hkc
  · cases hb : x.bgp with
    | none => exact LeanBatfish.Smt.triple_bgp_none hb
    | some a =>
      have ht := hvc _ hs x (by intro p hp; cases hp; exact hnet) ⟨hx, by simp [hb, specOf]⟩
      simp only [specOf, T, tableOf, xfer, hidx] at ht
      refine triple_weak ht ?_
      intro o ho z hz
      subst hz
      rw [hidx]
      exact ho.1
  · intro hnb
    have hg := iface_generated hx
    refine ⟨hg, ?_⟩
    have hbn : x.bgp = none := by
      cases hb : x.bgp with
      | none => rfl
      | some a => simp [Route.isBgpRoute, hb, hg] at hnb
    by_cases ho : roleOf l.sender = .origin
    · have ht := hvc _ (hsm ho) x (by intro p hp; cases hp; exact hnet) ⟨hx, by simp [hbn, specMainOf]⟩
      simp only [specMainOf, T, tableOf, xfer, hidx] at ht
      refine triple_weak ht ?_
      intro o ho z hz
      subst hz
      rw [hidx]
      exact ho.1
    · have := iface_bgp ho hx
      rw [hbn] at this
      cases this

/-- The name of `edge0_0`'s redistribution policy. -/
abbrev redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

theorem origin_facts_gen (N : Network) (o : Fin N.size) (h : originOkN N o = true) :
    N.routers[o].config.exportBgpFromBgpRib = true ∧
    (∃ p, N.routers[o].bgp = some p ∧ p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none) ∧
    (∃ pol, (configAt snapshot 108).routingPolicies.find? redistName = some pol) ∧
    (∃ c ∈ N.routers[o].base, c.network = FatTree.dst ∧ c.admin = 0 ∧ c.metric = 0 ∧
      c.nonRouting = false ∧ c.bgp = none ∧ c.protocol = .connected) ∧
    ∀ i : Fin N.size, roleOf i.val = .origin ↔ i.val = 108 := by
  unfold originOkN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · revert h2
    split
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
      intro h2
      exact ⟨p, hp, h2.1, h2.2⟩
    · intro h2; cases h2
  · exact Option.isSome_iff_exists.mp h3
  · simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at h4
    obtain ⟨j, hj, h4⟩ := h4
    exact ⟨_, Array.getElem_mem hj, by simp_all⟩
  · intro i
    have := List.all_eq_true.mp h5 i (List.mem_finRange i)
    rw [← beq_iff_eq (a := roleOf i.val), ← beq_iff_eq (a := i.val)]
    exact Bool.eq_iff_iff.mp (by simpa using this)

theorem origin_facts :
    (rt originIdx).config.exportBgpFromBgpRib = true ∧
    (∃ p, (rt originIdx).bgp = some p ∧ p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none) ∧
    (∃ pol, (configAt snapshot 108).routingPolicies.find? redistName = some pol) ∧
    (∃ c ∈ (rt originIdx).base, c.network = FatTree.dst ∧ c.admin = 0 ∧ c.metric = 0 ∧
      c.nonRouting = false ∧ c.bgp = none ∧ c.protocol = .connected) ∧
    ∀ i : Fin network.size, roleOf i.val = .origin ↔ i.val = 108 :=
  origin_facts_gen network originIdx originOk_eq

/-- The checks on a router, taken apart. -/
theorem routerOk_parts {r : Router} (h : routerOk r = true) :
    r.conditionalStatics.all (outsideB block ·.network) = true ∧
    r.vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    r.ospfLocal.all (outsideB block ·.network) = true ∧
    r.isisLocal1.all (outsideB block ·.network) = true ∧
    r.isisLocal2.all (outsideB block ·.network) = true ∧
    r.ospf = none ∧ r.isis = none ∧ r.ospfLinks = #[] ∧ r.isisLinks = #[] ∧
    r.announcements = #[] ∧ r.externalPeers = #[] ∧
    (∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false) ∧
    (∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
      l.sender ≠ r.index ∧ connectedFor r l.session.remoteIp = true) ∧
    (roleOf r.index = .origin → ∀ c ∈ r.base, block c.network = true →
      c.bgp = none ∧ c.generated = false ∧ c.protocol = .connected) ∧
    (roleOf r.index ≠ .origin → r.base.all (outsideB block ·.network) = true) := by
  unfold routerOk at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_, ?_⟩
  · revert h13
    split
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true']
      intro h; exact ⟨p, hp, h.1, h.2⟩
    · intro h; cases h
  · intro l hl
    have := Array.all_eq_true'.mp h14 l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.2⟩
  · intro ho c hc hb
    simp only [ho, ↓reduceIte, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h15
    rcases h15 c hc with h | h
    · rw [hb] at h; cases h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · intro ho
    simpa [ho] using h15

theorem cs_empty (c : Community) : ({} : CommunitySet).contains c = false := by
  show (#[] : Array Community).contains c = false
  simp

theorem render_empty : AsPath.render #[] = "" := rfl

theorem contains_empty (c : Community) : (({} : BgpAttrs).communities).contains c = false := by
  show (#[] : Array Community).contains c = false
  simp

set_option maxHeartbeats 2000000 in
/-- **Each router meets the conditions of `step_blockP`.** -/
theorem blockRouter (hvc : ∀ l ∈ T.links, T.Vc l) (v : Fin network.size) :
    BlockRouterP network block P M (rt v) := by
  obtain ⟨hidx, hok⟩ := router_facts v
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10, h11, ⟨p, hp, hagg, _⟩, h13, h14, h15⟩ :=
    routerOk_parts hok
  obtain ⟨hexp, ⟨p0, hp0, hred, hind⟩, _, _, hrole⟩ := origin_facts
  refine ⟨?_, h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro y hy hyb
    by_cases ho : roleOf (rt v).index = .origin
    · obtain ⟨hb, hg, hpr⟩ := h14 ho y hy hyb
      show Iface _ _
      rw [ho]
      simp only [Iface, Exportable, Route.asPath, hb, Option.map_none, Option.getD_none,
        render_empty, cs_empty, hg, hpr, true_and, and_true, or_true, reduceCtorEq,
        and_self]
    · exact absurd hyb (outside_of_outsideB (Array.all_eq_true'.mp (h15 ho) y hy))
  · simp [OspfOwnP, h6]
  · simp [IsisOwnP, h7]
  · refine ⟨by simp [h10], ?_, ?_, ?_, ?_, ?_, send_ok hvc v⟩
    · intro q hq; rw [hp] at hq; cases hq; simp [hagg]
    · intro q hq name mech hm pol hpol x hx hxb
      by_cases ho : roleOf (rt v).index = .origin
      · -- `edge0_0`: its redistribution policy keeps routes within its interface.
        have hv : v = originIdx := Fin.ext ((hrole v).mp (hidx ▸ ho))
        subst hv
        rw [hp0] at hq; cases hq
        simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
          List.mem_nil_iff, or_false, hred, hind] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [config_eq originIdx] at hpol ⊢
          show FitsOptP block (Iface _) _
          change Iface _ x at hx
          rw [ho] at hx ⊢
          exact LeanBatfish.Smt.fitsOptP_of_triple
            (triple_weak (R := fun o => ∀ z, o = some z → Iface .origin z)
              (origin_redistribute p0 pol hpol x hx) fun o h z hz => (h z hz).1)
        · cases hpol
      · -- Other routers: their routes for the destination are BGP routes.
        have hbgp : x.isBgpRoute = true := by
          simp [Route.isBgpRoute, iface_bgp ho hx, iface_generated hx]
        rw [redistribute_bgpRoute hbgp]
        intro y hy; cases hy
    · intro ip s hs; rw [h11] at hs; simp at hs
    · intro l hl k _; exact (h13 l hl).1
    · intro l hl k _; exact (h13 l hl).2.1

/-! ## The CB-graph -/

theorem states_keeps_gen (N : Network) {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlockP block (P w.val) (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem quiet_eq {v : Fin network.size} {x : Input} (h : FatTree.Quiet network v x) : x = #[] := h

theorem update_eq {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    (hx : FatTree.Quiet network v x) :
    ∃ st, (rt v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_eq v Y x (by rw [quiet_eq hx]; simp)

theorem inv_update (hvc : ∀ l ∈ T.links, T.Vc l) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w.val) (Y w)) :
    KeepsBlockP block (P v.val) (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq (Y := Y) hx
  rw [hupd]
  have hidx := (router_facts v).1
  have hk := states_keeps_gen network hY
  have := step_blockP hst (blockRouter hvc v) (hk _)
    (by rw [quiet_eq hx]; simp) (fun l _ => hk _) (fun l _ => hk _) (fun l _ => hk _)
  rwa [hidx] at this

end FatTree.Guarded.K12.Trial
