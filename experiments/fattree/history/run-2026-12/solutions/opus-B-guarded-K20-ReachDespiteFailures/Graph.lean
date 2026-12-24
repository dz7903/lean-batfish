import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Lemmas

/-!
# A CB-graph for reaching the destination, from checks computed on the network

For any network `N` and finite sets `U v` of routes for the destination `dst`, the CB-graph
has two predicates per router:

* `conn`: the main RIB is one `mainRib` built and holds the router's connected routes, so
  the next hops of its BGP sessions resolve. A CB-root at every router.
* `dst`: the router selects a route for `dst` that it exports. A CB-root at the origin `o`
  (which needs `conn`), and CB-edges given as a list (each needs `conn` of its router).

The invariant is that every route for `dst` a router holds is one of `U v` (`KeepsBlock`).
The verification conditions follow from Boolean checks on the network (`Checks`), which
`native_decide` settles for a concrete network.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph

/-- The predicates of a router. -/
inductive Idx
  | conn
  | dst
  deriving DecidableEq, Repr, Hashable

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- A router's connected routes, which nothing beats in its main RIB. -/
def base0 (r : Router) : Array Route :=
  r.base.filter fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting

/-- Router `k` in state `X` keeps `r` for export. -/
def Exportable (k : Router) (X : RouterState) (r : Route) : Prop :=
  (Rib.ofRoutes X.main).isActive r = true ∨
    (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self)

/-- The converged predicates. -/
def QQ (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, X => (∃ rs, X.main = mainRib rs) ∧ ∀ c ∈ base0 N.routers[v], c ∈ X.main
  | .dst, X => ∃ r ∈ X.bgpBest, blk r.network = true ∧ Exportable N.routers[v] X r ∧
      (r.nonRouting = false → 1 ≤ r.admin)

/-! ## Checks -/

/-- Address `nh` resolves through a connected route of `r`. -/
def resolvesB (r : Router) (nh : Ip) : Bool :=
  (base0 r).any fun c => !c.nonForwarding && c.network == Prefix.make nh c.network.len

/-- Router `k` sends `x` over link `l` of router `r`, and `r` takes it, with a next hop that
resolves through its connected routes. -/
def sendB (k r : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some y) => match Bgp.importRoute r.config l.session y with
    | .ok (some z) => blk z.network && match z.nextHop with
      | .ip nh => resolvesB r nh
      | _ => true
    | _ => false
  | _ => false

/-- A CB-edge whose source sends every route for `dst` it may hold over a link to its router. -/
def edgeB (N : Network) (U : Nat → Array Route) (e : Edge N.size Idx) : Bool :=
  e.src != e.dst && e.prem == .dst && e.concl == .dst && e.own == [.conn] &&
  N.routers[e.src].bgp.isSome &&
  N.routers[e.dst].bgpLinks.any fun l => l.sender == e.src.val &&
    !l.session.reverse.additionalPaths &&
    (U e.src).all fun x => !blk x.network || (!x.nonRouting && x.admin == 0) ||
      sendB N.routers[e.src] N.routers[e.dst] l x

/-- Router `r` keeps for export a route `x` for `dst` it holds in its best paths. -/
def exportableB (r : Router) (Ur : Array Route) (x : Route) : Bool :=
  (r.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self) ||
  (base0 r).contains x ||
  ((match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) && !x.nonRouting && r.base.all (outsideB blk ·.network) &&
    Ur.all fun y => !blk y.network || y.nonRouting ||
      !Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference x))

/-- Every route for `dst` router `r` may hold is kept for export. -/
def destB (r : Router) (Ur : Array Route) : Bool :=
  r.bgp.isSome && Ur.all fun x => !blk x.network || exportableB r Ur x

/-- The origin redistributes one of its connected routes into a route for `dst`. -/
def originB (r : Router) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => (base0 r).any fun c => match Bgp.redistribute r.config p pol mech c with
      | .ok (some y) => blk y.network
      | _ => false
    | none => false
  | none => false

/-- The BGP candidates of router `r` that are routing routes have a distance of at least 1
(`bgpCandidates_admin`). -/
def adminB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => true) &&
  r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  r.bgpLinks.all fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)

/-- The checks on the network. -/
structure Checks (N : Network) (U : Nat → Array Route) (o : Fin N.size)
    (edges : List (Edge N.size Idx)) : Prop where
  step : N.stepCheck = true
  index : (List.finRange N.size).all (fun i => N.routers[i].index == i.val) = true
  block : (List.finRange N.size).all
    (fun i => N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i]) = true
  dest : (List.finRange N.size).all (fun i => destB N.routers[i] (U i)) = true
  origin : originB N.routers[o] = true
  edges : edges.all (edgeB N U) = true
  admin : (List.finRange N.size).all (fun i => adminB N.routers[i]) = true

/-! ## Soundness of the checks -/

section
variable {N : Network} {U : Nat → Array Route} {o : Fin N.size}
  {edges : List (Edge N.size Idx)} (hc : Checks N U o edges)
include hc

theorem Checks.index' (i : Fin N.size) : N.routers[i].index = i.val := by
  have := hc.index
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at this
  exact this i

theorem Checks.block' (i : Fin N.size) :
    N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
  have := hc.block
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at this
  exact this i

theorem Checks.dest' (i : Fin N.size) : destB N.routers[i] (U i) = true := by
  have := hc.dest
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at this
  exact this i

theorem Checks.edge' {e : Edge N.size Idx} (he : e ∈ edges) : edgeB N U e = true := by
  have := hc.edges
  simp only [List.all_eq_true] at this
  exact this e he

end

theorem states_fin {N : Network} (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states]

theorem keeps_states {N : Network} {U : Nat → Array Route} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlock blk (U w.val) (Y w)) (k : Nat) : KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem update_step {N : Network} (hs : N.stepCheck = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st :=
  update_ok N hs v Y #[] (by simp)

section
variable {N : Network} {U : Nat → Array Route} {o : Fin N.size}
  {edges : List (Edge N.size Idx)} (hc : Checks N U o edges)
include hc

/-- A successful step keeps the invariant. -/
theorem Checks.keeps_step {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlock blk (U w.val) (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    KeepsBlock blk (U v) st := by
  have h := step_block (menu := fun _ _ => #[]) hst (hc.block' v)
    (by rw [hc.index' v, states_fin]; exact hY v) (by simp)
    (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  rwa [hc.index' v] at h

theorem Checks.inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w : Fin N.size, KeepsBlock blk (U w.val) (Y w)) :
    KeepsBlock blk (U v) (N.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc.step v Y
  rw [heq]
  exact hc.keeps_step hY hst

/-- After any update, the main RIB is a `mainRib` that holds the connected routes. -/
theorem Checks.conn_update (v : Fin N.size) (Y : Fin N.size → RouterState) :
    QQ N v .conn (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step hc.step v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨⟨_, hmain⟩, fun c hcb => ?_⟩
  rw [hmain]
  have ⟨hcbase, hcp⟩ := Array.mem_filter.mp hcb
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcp
  obtain ⟨⟨ha, hm⟩, hnr⟩ := hcp
  refine mem_mainRib_of_best ?_ hnr fun y _ _ _ => ?_
  · simp only [Array.mem_append]
    left; left; left; left; left; exact hcbase
  · have : Rib.mainPreference c = (0, 0) := by simp [Rib.mainPreference, ha, hm]
    rw [this]; exact morePreferred_zero _

/-- A route for `dst` among the best paths an update gives is kept for export. -/
theorem Checks.exportable_of_best {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlock blk (U w.val) (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) {b : Route}
    (hb : b ∈ st.bgpBest) (hbn : blk b.network = true) : Exportable N.routers[v] st b := by
  have hkeep := hc.keeps_step hY hst
  have hbU : b ∈ U v := (Every.ofKeeps hkeep).2.2.1 b hb hbn
  have hd := hc.dest' v
  simp only [destB, Bool.and_eq_true, Array.all_eq_true'] at hd
  have hx := hd.2 b hbU
  simp only [hbn, Bool.not_true, Bool.false_or] at hx
  simp only [exportableB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true'] at hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rcases hx with (⟨hexp, hself⟩ | hbase) | ⟨⟨⟨hmp, hnr⟩, hbo⟩, hall⟩
  · exact Or.inr ⟨hexp, hself⟩
  · -- A connected route: in the main RIB, as nothing beats it.
    left
    rw [hmain]
    apply isActive_mainRib
    have hcb := Array.contains_iff_mem.mp hbase
    have ⟨hcbase, hcp⟩ := Array.mem_filter.mp hcb
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcp
    obtain ⟨⟨ha, hm⟩, hnr⟩ := hcp
    refine mem_mainRib_of_best ?_ hnr fun y _ _ _ => ?_
    · simp only [Array.mem_append]
      left; left; left; left; left; exact hcbase
    · have : Rib.mainPreference b = (0, 0) := by simp [Rib.mainPreference, ha, hm]
      rw [this]; exact morePreferred_zero _
  · -- A BGP best path: in the main RIB, as every route for `dst` offered is one of `U v`,
    -- none of which beats it.
    left
    obtain ⟨p, hp⟩ : ∃ p, N.routers[v].bgp = some p := by
      cases h : N.routers[v].bgp with
      | none => rw [h] at hmp; cases hmp
      | some p => exact ⟨p, rfl⟩
    rw [hp] at hmp
    simp only [Bool.not_eq_true'] at hmp hnr
    obtain ⟨others, hothers, hmain'⟩ := step_main_block (menu := fun _ _ => #[]) hst
      (hc.block' v) (Array.all_eq_true'.mpr hbo) (by rw [hc.index' v, states_fin]; exact hY v)
      (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
    rw [hmain']
    apply isActive_mainRib
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      simp [exposed, hmp]
    simp only [hp, hexp]
    refine mem_mainRib_of_best (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
      hnr fun y hy hyn hynr => ?_
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (show blk y.network = true by rw [hyn]; exact hbn) (hothers y hy)
    · have hyb := (Array.mem_filter.mp hy).1
      have hyU : y ∈ U v := (Every.ofKeeps hkeep).2.2.1 y hyb (by
        show blk y.network = true; rw [hyn]; exact hbn)
      have := hall y hyU
      simp only [show blk y.network = true by rw [hyn]; exact hbn, hynr, Bool.not_true,
        Bool.false_or, Bool.not_eq_true'] at this
      simpa using this

end

section
variable {N : Network} {U : Nat → Array Route} {o : Fin N.size}
  {edges : List (Edge N.size Idx)} (hc : Checks N U o edges)
include hc

theorem Checks.bgp_some (v : Fin N.size) : ∃ p, N.routers[v].bgp = some p := by
  have hd := hc.dest' v
  simp only [destB, Bool.and_eq_true, Option.isSome_iff_exists] at hd
  exact hd.1

/-- The best paths of an update, as the selection among its candidates. -/
theorem Checks.cands {v : Fin N.size} {Y : Fin N.size → RouterState} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧ st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
          cands).2 := by
  obtain ⟨p, hp⟩ := hc.bgp_some v
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hc.index' v, states_fin] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, hp, cands, hcands, by rw [← hsel]⟩

/-- The routing routes among the best paths of an update have a distance of at least 1. -/
theorem Checks.admin_of_best {v : Fin N.size} {Y : Fin N.size → RouterState} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) {b : Route}
    (hb : b ∈ st.bgpBest) : b.nonRouting = false → 1 ≤ b.admin := by
  obtain ⟨p, hp, cands, hcands, hsel⟩ := hc.cands hst
  rw [hsel] at hb
  have ha := hc.admin
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at ha
  have ha := ha v
  simp only [adminB, hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩ := ha
  exact bgpCandidates_admin hcands hka hann hagg hext hlink b (mem_selectBgp (Or.inr hb))

theorem Checks.edge_update {e : Edge N.size Idx} (he : e ∈ edges) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N e.dst x) (hY : ∀ w : Fin N.size, KeepsBlock blk (U w.val) (Y w))
    (hQ : QQ N e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, QQ N e.dst j (Y e.dst)) :
    QQ N e.dst e.concl (N.system.update e.dst Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  have hb := hc.edge' he
  simp only [edgeB, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true,
    Array.any_eq_true', Array.all_eq_true', Bool.not_eq_true', Bool.or_eq_true,
    Option.isSome_iff_exists] at hb
  obtain ⟨⟨⟨⟨⟨_, hprem⟩, hconcl⟩, hown'⟩, ⟨pk, hpk⟩⟩, l, hl, ⟨hls, hap⟩, hsend⟩ := hb
  rw [hprem] at hQ
  rw [hconcl]
  have hconn := hown .conn (by rw [hown']; simp)
  obtain ⟨st, hst, heq⟩ := update_step hc.step e.dst Y
  rw [heq]
  obtain ⟨p, hp, cands, hcands, hsel⟩ := hc.cands hst
  have hk : N.routers[l.sender]? = some N.routers[e.src] := by
    rw [hls]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [hls, states_fin] at hxs
  obtain ⟨r, hr, hrn, hrexp, hradm⟩ := hQ
  have hrU : r ∈ U e.src := (Every.ofKeeps (hY e.src)).2.2.1 r hr hrn
  have hs : sendB N.routers[e.src] N.routers[e.dst] l r = true := by
    rcases hsend r hrU with (h | ⟨h1, h2⟩) | h
    · rw [hrn] at h; cases h
    · have := hradm h1; omega
    · exact h
  unfold sendB at hs
  split at hs
  · rename_i y hy
    split at hs
    · rename_i z hz
      simp only [Bool.and_eq_true] at hs
      obtain ⟨hzn, hres⟩ := hs
      have hyxs := exports_mem' hxs hpk (by simpa using hap) hr hrexp hy
      have hzres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
        unfold resolvedIn
        split
        · rename_i nh hnh
          rw [hnh] at hres
          simp only [resolvesB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
            beq_iff_eq] at hres
          obtain ⟨c, hcb, hcf, hcn⟩ := hres
          obtain ⟨⟨rs, hrs⟩, hcm⟩ := hconn
          have hcm := hcm c hcb
          rw [hrs] at hcm ⊢
          have := resolvable_mainRib (ip := nh) hcm hcf c.network.len.isLt (by rw [Fin.eta]; exact hcn)
          simp [this]
        · rfl
      have hl' : l ∈ N.routers[e.dst].bgpLinks := hl
      obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcands).2 l hl' _ hk xs (by rw [hls, states_fin]; exact hxs) y hyxs z hz hzres
      obtain ⟨b, hbb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y e.dst).main) (old := (Y e.dst).bgp) hy'
      rw [← hsel] at hbb
      have hy'n : y'.network = z.network := congrArg Prod.fst hkey
      have hbblk : blk b.network = true := by rw [hbn, hy'n]; exact hzn
      exact ⟨b, hbb, hbblk, hc.exportable_of_best hY hst hbb hbblk, hc.admin_of_best hst hbb⟩
    · cases hs
  · cases hs

theorem Checks.origin_update (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N o x) (hY : ∀ w : Fin N.size, KeepsBlock blk (U w.val) (Y w))
    (hconn : QQ N o .conn (Y o)) : QQ N o .dst (N.system.update o Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc.step o Y
  rw [heq]
  obtain ⟨p, hp, cands, hcands, hsel⟩ := hc.cands hst
  have horig := hc.origin
  simp only [originB, hp, List.any_eq_true] at horig
  obtain ⟨⟨name, mech⟩, hm, horig⟩ := horig
  split at horig
  · rename_i pol hpol
    simp only [Array.any_eq_true'] at horig
    obtain ⟨c, hcb, horig⟩ := horig
    split at horig
    · rename_i y hy
      obtain ⟨y', hy', hy'n⟩ := bgpCandidates_orig hcands hm hpol (hconn.2 c hcb) hy
      obtain ⟨b, hbb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hy'
      rw [← hsel] at hbb
      have hbblk : blk b.network = true := by rw [hbn, hy'n]; exact horig
      exact ⟨b, hbb, hbblk, hc.exportable_of_best hY hst hbb hbblk, hc.admin_of_best hst hbb⟩
    · cases horig
  · cases horig

end

/-! ## The CB-graph -/

/-- The CB-roots: `dst` at the origin (needing `conn`), and `conn` at every router. -/
def rootsOf (N : Network) (o : Fin N.size) : List (Root N.size Idx) :=
  { router := o, own := [.conn], concl := .dst } ::
    (List.finRange N.size).map fun v => { router := v, own := [], concl := .conn }

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph** of the network, from its checks. -/
def graph {N : Network} {U : Nat → Array Route} {o : Fin N.size} {edges : List (Edge N.size Idx)}
    (hc : Checks N U o edges) :
    SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv v X := KeepsBlock blk (U v.val) X
  Q := QQ N
  roots := rootsOf N o
  edges := edges
  edge_ne e he := by
    have hb := hc.edge' he
    simp only [edgeB, Bool.and_eq_true, bne_iff_ne] at hb
    exact hb.1.1.1.1.1
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := hc.inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [rootsOf, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with rfl | ⟨v, rfl⟩
    · exact hc.origin_update Y x hx hY (hown .conn (by simp))
    · unfold FatTree.Quiet at hx
      subst hx
      exact hc.conn_update v Y
  edge_update e he Y x hx hY hQ hown := hc.edge_update he Y x hx hY hQ hown

/-! ## The conclusion -/

/-- The candidate CB-edges: one over every BGP session, from `dst` of the sender to `dst` of
the receiver, needing `conn` of the receiver. -/
def candidateEdges (N : Network) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        some { src := ⟨l.sender, h⟩, prem := .dst, dst := v, own := [.conn], concl := .dst }
      else none

/-- The CB-edges: the candidates that pass their check. -/
def edgesOf (N : Network) (U : Nat → Array Route) : List (Edge N.size Idx) :=
  (candidateEdges N).filter (edgeB N U)

theorem edgesOf_ok (N : Network) (U : Nat → Array Route) :
    (edgesOf N U).all (edgeB N U) = true := by
  simp only [edgesOf, List.all_eq_true, List.mem_filter]
  exact fun _ h => h.2

/-- The edge routers, as targets of the CB-graph. -/
def targetsOf (N : Network) : List (Fin N.size × Idx) :=
  (List.finRange N.size).filterMap fun i =>
    if FatTree.tier (FatTree.hostOf N i) = some 0 then some (i, .dst) else none

/-- No router has a BGP session with itself. -/
def noSelfB (N : Network) : Bool :=
  (List.finRange N.size).all fun i => N.routers[i].bgpLinks.all fun l => l.sender != i.val

/-- **Every edge router reaches the destination despite `k` failed links**, from the checks of
the CB-graph and `k + 1` link-disjoint chains to every edge router's `dst`. -/
theorem reach_of_checks {N : Network} {U : Nat → Array Route} {o : Fin N.size}
    {edges : List (Edge N.size Idx)} (hc : Checks N U o edges) (k : Nat)
    (cert : Fin N.size × Idx → List Chain)
    (hcert : (targetsOf N).all (fun f => chainsOk (rootsOf N o) edges k f.1 f.2 (cert f)) = true)
    (hself : noSelfB N = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ReachDespiteFailures.Requirement N) := by
  refine (graph hc).eventuallyStable_chains (X := N.init) (fun _ => keepsBlock_empty)
    (targetsOf N) k cert (fun f hf => List.all_eq_true.mp hcert f hf) _ ?_ (FatTree.bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, Idx.dst) ∈ targetsOf N := by
      simp only [targetsOf, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨i, by simp [show FatTree.tier (FatTree.hostOf N i) = some 0 from hi]⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, by simpa [blk] using hrn⟩
  · intro x hx
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hls⟩ := hF _ hij
    have hne : i ≠ j := by
      intro h
      subst h
      simp only [noSelfB, List.all_eq_true, List.mem_finRange, Array.all_eq_true', bne_iff_ne,
        ne_eq, true_implies] at hself
      exact hself i l hl hls
    refine ⟨?_, ⟨i, j⟩, hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact fun h => hne h.symm
    · rcases hx with rfl | rfl <;> simp [sameLink]

/-- All the checks of `reach_of_checks`, as one computation, with the edges that pass their
check and chains found by search (`findChains`, not trusted). -/
def allChecks (N : Network) (U : Nat → Array Route) (o : Fin N.size) (k : Nat) : Bool :=
  let edges := edgesOf N U
  let roots := rootsOf N o
  N.stepCheck &&
  (List.finRange N.size).all (fun i => N.routers[i].index == i.val) &&
  (List.finRange N.size).all (fun i => N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i]) &&
  (List.finRange N.size).all (fun i => destB N.routers[i] (U i)) &&
  originB N.routers[o] &&
  (List.finRange N.size).all (fun i => adminB N.routers[i]) &&
  noSelfB N &&
  (targetsOf N).all fun f => chainsOk roots edges k f.1 f.2 (findChains roots edges (k + 1) f.1 f.2)

theorem reach_of_allChecks {N : Network} {U : Nat → Array Route} {o : Fin N.size} {k : Nat}
    (h : allChecks N U o k = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ReachDespiteFailures.Requirement N) := by
  simp only [allChecks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hi⟩, hb⟩, hd⟩, ho⟩, ha⟩, hself⟩, hch⟩ := h
  exact reach_of_checks ⟨hs, hi, hb, hd, ho, edgesOf_ok N U, ha⟩ k _ hch hself F hF hk

end FatTree.Trial
