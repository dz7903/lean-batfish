import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Deliver
import experiments.fattree.runs.trial.Bridge

/-!
# The converges-before graph

Each router has three predicates:

* 0: the addresses of its BGP neighbors resolve in its main RIB (a root: its connected routes);
* 1: it selects a route for the destination that it sends to its neighbors: one active in its
  main RIB, or, at `edge0_0`, the route it originates;
* 2 (`edge0_0` only): its main RIB has its connected route to the destination (a root).

`edge0_0` reaches 1 from its own 2 (a root). Over each link of `deliverTable` (up from
`edge0_0` to the aggregation routers of pod 0, up to the cores and down to the edge routers of
pod 0, down from the cores to the aggregation routers of the other pods and from these to their
edge routers), a router reaches 1 from its neighbor's 1 and its own 0: the neighbor sends its
route (`deliver_vc`, by the solver), the router imports it, and selects some route for the
destination, which its interface says is a routing route, and so active in its main RIB.
-/

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory Std.WP
open LeanBatfish.Reasoning
open IndexedCBGraph

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-! ## The invariant is kept -/

theorem blockRouter (v : Fin network.size) :
    BlockRouterP network block P (fun _ _ _ => False) network.routers[v] := by
  have hs := rspec v
  refine { base := ?_, statics := hs.cstat, generated := hs.gen, ospfLocal := hs.ospfLocal,
           isisLocal1 := hs.isis1, isisLocal2 := hs.isis2, ospfOwn := ?_, isisOwn := ?_,
           bgp := ?_ }
  · intro y hy hin
    rw [index_eq v]
    have hyn : y.network = dst := by simpa [InBlock, block] using hin
    by_cases h0 : role v = 0
    · obtain ⟨h1, h2, h3, _⟩ := hs.base0 h0 y hy hyn
      unfold P; rw [h0]; exact Or.inl ⟨h1, h2, h3⟩
    · exact absurd hin (outside_of_outsideB (Array.all_eq_true'.mp (hs.base h0) y hy))
  · unfold OspfOwnP; rw [hs.ospf]; trivial
  · unfold IsisOwnP; rw [hs.isis]; trivial
  · refine { announcements := by rw [hs.ann]; simp, aggregates := ?_, origination := origination v,
             external := ?_, addPaths := ?_, generated := ?_, send := send_fits v }
    · intro p hp
      obtain ⟨p', hp', _, ha, _⟩ := hs.bgp
      rw [hp] at hp'; cases hp'; rw [ha]; simp
    · intro ip s hmem; rw [hs.ext] at hmem; simp at hmem
    · intro l hl k hk
      exact (link_spec (hs.links l hl)).2.2.1.choose_spec.2.1
    · intro l hl k hk
      exact (link_spec (hs.links l hl)).2.2.1.choose_spec.2.2

theorem step_inv {v : Fin network.size} {Y : network.system.States} (hY : ∀ w, Inv w (Y w))
    {x : Input} (hx : x = #[]) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have hk := step_blockP (M := fun _ _ _ => False) h (blockRouter v)
    (by rw [index_eq v]; exact (states_inv hY v).1) (by subst hx; simp)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [index_eq v] at hk
  exact ⟨hk, step_fwd h (rspec v).fwd (fun k => (states_inv hY k).2) (by subst hx; simp)⟩

theorem stepCheck_ok : network.stepCheck = true := allChecks_spec.1

theorem update_step (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : x = #[]) : ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (by subst hx; simp)

theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  exact step_inv hY hx hst

/-! ## The converged predicates -/

/-- The converged predicates. -/
def Q (v : Fin network.size) (j : Nat) (s : RouterState) : Prop :=
  match j with
  | 0 => ∀ l ∈ (network.routers[v]).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true
  | 1 => (∃ rs, s.main = mainRib rs) ∧ ∃ r ∈ s.bgpBest, r.network = dst ∧
      ((role v ≠ 0 ∧ r ∈ s.main) ∨ (role v = 0 ∧ (r.bgp.map (·.receivedFrom)) = some .self))
  | _ => ∃ c ∈ s.main, c.network = dst ∧ c.generated = false ∧ c.bgp = none ∧
      c.protocol = .connected

/-- The roots: every router's predicate 0, and `edge0_0`'s 2 and 1. -/
def roots : List (Root network.size Nat) :=
  (List.finRange network.size).map (fun v => ⟨v, [], 0⟩) ++ [⟨e00, [], 2⟩, ⟨e00, [2], 1⟩]

/-- The edges: over the links of `deliverTable`. -/
def edges : List (Edge network.size Nat) :=
  deliverTable.links.filterMap fun l =>
    if h : l.sender < network.size ∧ l.receiver < network.size then
      some ⟨⟨l.sender, h.1⟩, 1, ⟨l.receiver, h.2⟩, [0], 1⟩
    else none

/-! ## One update: what it builds -/

theorem update_main {v : Fin network.size} {Y : network.system.States} {st : RouterState}
    {x : Input} (h : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ (network.routers[v]).base, c ∈ rs := by
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  exact ⟨_, hmain, fun c hc => by
    simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩

theorem root0 (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Q v 0 (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hinv := step_inv hY hx hst
  obtain ⟨rs, hmain, hbase⟩ := update_main hst
  intro l hl
  obtain ⟨_, _, _, c, hc, hcr, hcn⟩ := link_spec ((rspec v).links l hl)
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hbase c hc, rfl, hcr⟩
  have hfwd : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y (by rw [hmain]; exact hy)
  rw [hmain]
  exact resolvable_mainRib hy hfwd (by decide) (hyn.trans hcn)

theorem root2 (Y : network.system.States) (x : Input) (hx : Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) : Q e00 2 (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step e00 Y hx
  rw [heq]
  have hinv := step_inv hY hx hst
  obtain ⟨rs, hmain, hbase⟩ := update_main hst
  obtain ⟨c, hc, hcn, hcr⟩ := (rspec e00).base0' role_e00
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hbase c hc, hcn, hcr⟩
  have hy' : y ∈ st.main := by rw [hmain]; exact hy
  have hfit := (Every.ofKeepsP hinv.1).1 y hy' (by simp [InBlock, block, hyn])
  unfold P at hfit
  rw [show (e00 : Nat) = 300 from rfl, role_e00] at hfit
  rcases hfit with ⟨h1, h2, h3⟩ | ho
  · exact ⟨y, hy', hyn, h1, h2, h3⟩
  · exfalso
    have := mainRib_routing hy
    rw [ho.2.1] at this; cases this

/-! ## One update: the BGP RIB -/

theorem states_eq (Y : network.system.States) (w : Fin network.size) :
    network.states Y w.val = Y w := by
  unfold Network.states
  simp only [w.isLt, ↓reduceDIte]
  rfl

theorem iface_routing {k : Nat} (hk : k ≠ 0) {x : Route} (h : Iface k x) :
    x.nonRouting = false := by
  rcases k with _ | _ | _ | _ | _ | k
  · contradiction
  all_goals
    simp only [Iface] at h
    exact h.2.1

/-- A candidate for the destination is in the selection. -/
theorem select_dst {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {y : Route}
    (hy : y ∈ cands) (hn : y.network = dst) :
    ∃ b ∈ (selectBgp st main old cands).2, b.network = dst := by
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := st) (main := main) (old := old) hy
  exact ⟨b, hb, hbn.trans hn⟩

/-- The BGP RIB of an update selects a route for the destination when it has a candidate, one
only, and only candidates. -/
theorem select_dst' {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {s : RouterState} (hres : (s.bgp, s.bgpBest) = selectBgp st main old cands) {y : Route}
    (hy : y ∈ cands) (hn : y.network = dst) :
    (∃ b ∈ s.bgpBest, b.network = dst) ∧
    (∀ b ∈ s.bgpBest, ∀ b' ∈ s.bgpBest, b'.network = b.network → b' = b) ∧
    (∀ b ∈ s.bgpBest, b ∈ cands) := by
  have hbe : s.bgpBest = (selectBgp st main old cands).2 := by rw [← hres]
  rw [hbe]
  refine ⟨select_dst hy hn, fun b hb b' hb' h => best_unique hb' hb h,
    fun b hb => mem_selectBgp (Or.inr hb)⟩

/-- What `edge0_0` originates from its connected route is a candidate. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]))
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {c z : Route} (hc : c ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech c = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hzin : z ∈ zs := collect_mem hzs' (Array.mem_toList_iff.mpr hc) (zs := #[z])
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have horig' : z ∈ originated := collect_mem horig hmem hzs hzin
  obtain ⟨w, hw, hwn⟩ := localBest_nonempty p originated horig'
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
      match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := w)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  exact ⟨y, hy, (congrArg Prod.fst hyk).trans hwn⟩

/-- `edge0_0` has the policy of its `network` statements. -/
theorem origPolicy_isSome :
    (snapshot.configs[300]!.routingPolicies.find? origPolicyName).isSome = true := by
  native_decide

theorem root1 (Y : network.system.States) (x : Input) (hx : Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q e00 2 (Y e00)) : Q e00 1 (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step e00 Y hx
  rw [heq]
  obtain ⟨rs, hmain, _⟩ := update_main hst
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  have hs := rspec e00
  obtain ⟨p, hp, _, hagg, hpols⟩ := hs.bgp
  obtain ⟨hred, hind⟩ := hpols role_e00
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : (network.routers[e00]).index = 300 := index_eq e00
  have hold : network.states Y (network.routers[e00]).index = Y e00 := by
    rw [hidx]; exact states_eq Y e00
  -- Every candidate is `edge0_0`'s own route.
  have hfit : Every (FitsP block Orig) cands := by
    refine bgpCandidates_fits (Q := Orig) (Pold := P 300) (Pk := P) (M := fun _ _ => False) hc
      (by rw [hs.ann]; simp) (by rw [hagg]; simp) ?_ ?_ ?_ ?_ ?_ ?_ (by subst hx; simp) ?_ ?_
    · intro name mech hmem pol hpol y hy hin
      have hy' : Iface 0 y := by unfold P at hy; rwa [role_e00] at hy
      exact origination_e00 p hp name mech hmem pol hpol y hy' hin
    · intro ip s hmem; rw [hs.ext] at hmem; simp at hmem
    · intro l hl k hk
      exact (link_spec (hs.links l hl)).2.2.1.choose_spec.2.1
    · intro l hl k hk
      exact (link_spec (hs.links l hl)).2.2.1.choose_spec.2.2
    · intro l hl k hk y hy hin
      have := send_fits_src e00 l hl k hk y hy hin
      unfold Src at this
      rwa [show (e00 : Nat) = 300 from rfl, role_e00] at this
    · rw [hold]
      have := (Every.ofKeepsP (hY e00).1).1
      exact this
    · intro l _; exact (Every.ofKeepsP (states_inv hY l.sender).1).1
    · intro l _; exact (Every.ofKeepsP (states_inv hY l.sender).1).2.2.1
  -- The connected route is redistributed.
  obtain ⟨c, hcm, hcn, hcg, hcb, hcp⟩ := hown
  have hcm' : c ∈ (network.states Y (network.routers[e00]).index).main := by rw [hold]; exact hcm
  have hcfg : (network.routers[e00]).config = snapshot.configs[300]! := config_e00
  have hpol : (some origPolicyName).bind (network.routers[e00]).config.routingPolicies.find? =
      some (snapshot.configs[300]!.routingPolicies.find? origPolicyName).get! := by
    rw [hcfg]
    have hsome := origPolicy_isSome
    simp only [Option.bind_some]
    revert hsome
    cases snapshot.configs[300]!.routingPolicies.find? origPolicyName with
    | none => intro h; cases h
    | some q => intro _; rfl
  obtain ⟨o, ho, hos⟩ := of_triple_ok (orig_deliver p c ⟨hcg, hcb, hcp⟩ hcn)
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp hos
  have hz : Bgp.redistribute (network.routers[e00]).config p
      (snapshot.configs[300]!.routingPolicies.find? origPolicyName).get! .redistribute c =
      .ok (some z) := by rw [hcfg]; exact ho
  obtain ⟨y, hy, hyn⟩ := originated_cand hc
    (name := some origPolicyName) (mech := .redistribute)
    (by rw [hs.exp, hred]; simp) hpol hcm' hz
  have hzn : z.network = dst := (redistribute_network hz).trans hcn
  obtain ⟨b, hb, hbn⟩ := select_dst (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (network.routers[e00]).index).main)
    (old := (network.states Y (network.routers[e00]).index).bgp) hy (hyn.trans hzn)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y (network.routers[e00]).index).main)
      (network.states Y (network.routers[e00]).index).bgp cands).2 := by
    rw [← hres]
  have hbo := hfit b (mem_selectBgp (Or.inr hb)) (by simp [InBlock, block, hbn])
  obtain ⟨_, _, a, ha, _, _, hrf, _⟩ := hbo
  refine ⟨⟨rs, hmain⟩, b, by rw [hbest]; exact hb, hbn, Or.inr ⟨role_e00, by simp [ha, hrf]⟩⟩

/-! ## The edges -/

theorem edge_spec {e : Edge network.size Nat} (he : e ∈ edges) :
    ∃ (v : Fin network.size), ∃ bl ∈ (network.routers[v]).bgpLinks,
      e.src.val = bl.sender ∧ e.dst = v ∧ e.prem = 1 ∧ e.own = [0] ∧ e.concl = 1 ∧
      chainLabel (role bl.sender, role v) = true ∧
      deliverTable.Vc ⟨bl.sender, v, bl.session, false, (role bl.sender, role v)⟩ := by
  unfold edges at he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  split at hle
  · rename_i hlt
    cases hle
    have hl' := hl
    simp only [deliverTable, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hl'
    obtain ⟨hls, hmain, hch⟩ := hl'
    unfold linkSpecs at hls
    obtain ⟨i, hi, hls⟩ := List.mem_flatMap.mp hls
    obtain ⟨bl, hbl, hls⟩ := List.mem_flatMap.mp hls
    have hi' : i < network.size := List.mem_range.mp hi
    rw [getElem!_pos network.routers i hi'] at hbl
    have hspec : l = ⟨bl.sender, i, bl.session, false, (role bl.sender, role i)⟩ := by
      split at hls
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl
        · rfl
        · simp at hmain
      · simp only [List.mem_singleton] at hls
        exact hls
    subst hspec
    refine ⟨⟨i, hi'⟩, bl, Array.mem_toList_iff.mp hbl, rfl, rfl, rfl, rfl, rfl, hch, ?_⟩
    exact deliver_vc _ hl
  · cases hle

theorem edge_core {u v : Fin network.size} {bl : BgpLink}
    (hbl : bl ∈ (network.routers[v]).bgpLinks) (hub : u.val = bl.sender)
    (hch : chainLabel (role bl.sender, role v) = true)
    (hvc : deliverTable.Vc ⟨bl.sender, v, bl.session, false, (role bl.sender, role v)⟩)
    (Y : network.system.States) (x : Input) (hx : x = #[]) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q u 1 (Y u)) (hown0 : Q v 0 (Y v)) : Q v 1 (network.system.update v Y x) := by
  have hv0 : role v ≠ 0 := by
    intro h; rw [h] at hch; simp [chainLabel] at hch
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hinv := step_inv hY hx hst
  have hs := rspec v
  obtain ⟨p, hp, hmulti, _, _⟩ := hs.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : (network.routers[v]).index = v := index_eq v
  have hXv : network.states Y (network.routers[v]).index = Y v := by
    rw [hidx]; exact states_eq Y v
  -- The sender's route, and that the sender sends it.
  obtain ⟨⟨rsu, hmu⟩, rb, hrb, hrbn, hexp⟩ := hsrc
  obtain ⟨_, _, ⟨k, hk, hap, _⟩, _⟩ := link_spec (hs.links bl hbl)
  have hku : k = network.routers[u] := by
    have : network.routers[bl.sender]? = some network.routers[u] := by rw [← hub]; simp
    rw [hk] at this; exact Option.some.inj this
  have hrbI : Iface (role u) rb :=
    (Every.ofKeepsP (hY u).1).2.2.1 rb hrb (by simp [InBlock, block, hrbn])
  have hsrc' : Src (role bl.sender) rb ∧ ((Rib.ofRoutes (Y u).main).isActive rb = true ∨
      ((network.routers[u]).config.exportBgpFromBgpRib = true ∧
        (rb.bgp.map (·.receivedFrom)) = some .self)) := by
    rw [← hub]
    rcases hexp with ⟨hu0, hrm⟩ | ⟨hu0, hrf⟩
    · refine ⟨src_of_iface hu0 (role_ne6 u) hrbI, Or.inl ?_⟩
      rw [hmu] at hrm ⊢; exact isActive_mainRib hrm
    · refine ⟨?_, Or.inr ⟨(rspec u).exp, hrf⟩⟩
      unfold Src; rw [hu0]
      rw [hu0] at hrbI
      rcases hrbI with ⟨_, hn, _⟩ | ho
      · simp [hn] at hrf
      · exact ho
  -- The link delivers it (by the solver).
  have ht : Triple (transfer (cfgOf bl.sender) (cfgOf v) bl.session rb) True
      (fun o => o.isSome = true ∧ ∀ z, o = some z → z.nextHop = .ip bl.session.remoteIp)
      (fun _ => False) := hvc rb (fun q hq => by cases hq; exact hrbn) hsrc'.1
  obtain ⟨o, ho, hos, hnh⟩ := of_triple_ok ht
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp hos
  obtain ⟨e', he', hz⟩ := ok_of_transfer ho
  have hcu : cfgOf bl.sender = k.config := cfgOf_eq hk
  have hcv : cfgOf v = (network.routers[v]).config := cfgOf_eq (by simp)
  rw [hcu] at he'
  rw [hcv] at hz
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hbl hk
  have hXu : network.states Y bl.sender = Y u := by rw [← hub]; exact states_eq Y u
  obtain ⟨pk, hpk, _⟩ := (rspec u).bgp
  have he'mem : e' ∈ xs := by
    rw [hXu] at hxs
    subst hku
    exact exports_mem' hxs hpk hap hrb hsrc'.2 he'
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y (network.routers[v]).index).main) z =
      true := by
    unfold resolvedIn; rw [hnh _ rfl, hXv]; simp [hown0 bl hbl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 bl hbl k hk xs hxs e' he'mem z hz hres'
  have hyn : y.network = dst := by
    have h1 := congrArg Prod.fst hyk
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network hz).1, (exportRoute_network he').1, hrbn]
  obtain ⟨⟨b, hbst, hbn⟩, huniq, _⟩ := select_dst' hres hy hyn
  -- It selects a route, a routing one: the only one for the destination its main RIB is offered.
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter v) (hs.base hv0)
    (by rw [hidx]; exact (states_inv hY v).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [hp] at hmain
  simp only [exposed, hmulti, Bool.not_false, ↓reduceIte] at hmain
  have hbI : Iface (role v) b := (Every.ofKeepsP hinv.1).2.2.1 b hbst (by simp [InBlock, block, hbn])
  have hbr := iface_routing hv0 hbI
  have hbm : b ∈ st.main := by
    rw [hmain]
    refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hbst, by simp [hbr]⟩))
      hbr ?_
    intro y hy hyn' _
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (by simp [InBlock, block, hyn', hbn]) (hoth y hy)
    · have hy' := (Array.mem_filter.mp hy).1
      exact huniq b hbst y hy' hyn'
  exact ⟨⟨_, hmain⟩, b, hbst, hbn, Or.inl ⟨hv0, hbm⟩⟩

theorem edge_update (e : Edge network.size Nat) (he : e ∈ edges) (Y : network.system.States)
    (x : Input) (hx : Quiet network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Q e.dst j (Y e.dst)) :
    Q e.dst e.concl (network.system.update e.dst Y x) := by
  obtain ⟨v, bl, hbl, hsv, hdv, hprem, hownl, hconcl, hch, hvc⟩ := edge_spec he
  rw [hconcl]
  rw [hprem] at hsrc
  have hown0 : Q e.dst 0 (Y e.dst) := hown 0 (by rw [hownl]; simp)
  subst hdv
  exact edge_core hbl hsv hch hvc Y x hx hY hsrc hown0

/-! ## The CB-graph -/

theorem edge_ne : ∀ e ∈ edges, e.src ≠ e.dst := by
  intro e he h
  obtain ⟨v, bl, hbl, hsv, hdv, _⟩ := edge_spec he
  have hne := (link_spec ((rspec v).links bl hbl)).2.1
  apply hne
  rw [← hsv, h, hdv]

theorem root_update : ∀ r ∈ roots, ∀ Y x, Quiet network r.router x → (∀ w, Inv w (Y w)) →
    (∀ j ∈ r.own, Q r.router j (Y r.router)) → Q r.router r.concl (network.system.update r.router Y x) := by
  intro r hr Y x hx hY hown
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ⟨v, rfl⟩ | rfl | rfl
  · exact root0 v Y x hx hY
  · exact root2 Y x hx hY
  · exact root1 Y x hx hY (hown 2 (by simp))

/-- **The CB-graph of the network.** -/
def graph : SystemCBGraph network.system (Quiet network) Nat {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := edge_ne
  inv_empty := inv_empty
  inv_update := inv_update
  root_update := root_update
  edge_update := edge_update

/-! ## The edge routers, and their chains -/

/-- The edge routers' predicate 1. -/
def targets : List (Fin network.size × Nat) :=
  (List.finRange network.size).filterMap fun (v : Fin network.size) =>
    if roleTier (role v) == 0 then some (v, 1) else none

/-- The chains of each target, found by search (not trusted: `chainsOk` checks them). -/
def cert (f : Fin network.size × Nat) : List Chain := findChains roots edges 10 f.1 f.2

theorem chains_ok : targets.all (fun f => chainsOk roots edges 9 f.1 f.2 (cert f)) = true := by
  native_decide

theorem tier_eq (i : Fin network.size) :
    FatTree.tier (FatTree.hostOf network i) = some (roleTier (role i)) := by
  have hb := bridgeChecks_ok
  simp only [bridgeChecks, Bool.and_eq_true] at hb
  have htiers := hb.2
  simp only [routerTierCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at htiers
  have hti := htiers i i.isLt
  rw [getElem!_pos network.routers i.val i.isLt] at hti
  exact hti.1

theorem requirement (Y : network.system.States) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have ht : roleTier (role i) = 0 := by
      have := tier_eq i
      unfold FatTree.IsEdge at hi
      rw [hi] at this
      exact (Option.some.inj this).symm
    have hmem : (i, 1) ∈ targets := by
      unfold targets
      exact List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [ht]⟩
    obtain ⟨_, b, hb, hbn, _⟩ := hQ (i, 1) hmem
    exact ⟨b, hb, hbn⟩
  · obtain ⟨hrb, hrn⟩ := hr
    have hfit := (Every.ofKeepsP (hY i).1).2.2.1 r hrb (by simp [InBlock, block, hrn])
    exact vf_of_iface i r hfit

end FatTree.Irregular.K20.Trial
