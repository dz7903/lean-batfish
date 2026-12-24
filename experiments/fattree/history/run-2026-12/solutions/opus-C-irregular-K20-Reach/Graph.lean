import experiments.fattree.runs.trial.Main

/-!
# The CB-graph of `reach`

Converged predicates, by router, indexed by `Bool`:

* `false` (*conn*): the router's main RIB resolves the address of every BGP neighbor, and at
  `edge0_0` it holds the connected route of the destination;
* `true` (*sel*): the router selects a BGP route for the destination.

Roots: *conn* at every router; *sel* at `edge0_0`, from its own *conn*. Edges: *sel* goes over
the links that `deliverPair` names, with the receiver's own *conn*.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Smt Std.WP LeanBatfish.Reasoning

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-- The converged predicates. -/
def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false, X => (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
    (roleAt v = .e00 → ∃ x ∈ X.main, x.network = FatTree.dst ∧ x.bgp = none ∧
      x.generated = false ∧ x.protocol = .connected)
  | true, X => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ ∃ a, r.bgp = some a

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hy)).1
  simpa using (Array.mem_filter.mp this).2

theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v = Y v := by
  simp [Network.states, v.isLt]

/-! ## Roots -/

theorem root_conn (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Q v false (network.system.update v Y x) := by
  have hinv := inv_update hvc v Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  refine ⟨fun l hl => ?_, fun he => ?_⟩
  · obtain ⟨-, -, -, -, -, b, hb, hbn, hbr⟩ := (rc v).links l hl
    obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = b.network := by
      rw [hmain]; exact mainRib_nonempty ⟨b, Array.mem_append_left _ (Array.mem_append_left _
        (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hb)))), rfl, hbr⟩
    have hf : y.nonForwarding = false := hinv.2.tables.1 y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hf (by decide) (hyn.trans hbn)
  · obtain ⟨-, ⟨b, hb, hbn, hbr⟩, -⟩ := (rc v).base he
    obtain ⟨y, hy', hyn⟩ : ∃ y ∈ st.main, y.network = b.network := by
      rw [hmain]; exact mainRib_nonempty ⟨b, Array.mem_append_left _ (Array.mem_append_left _
        (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hb)))), rfl, hbr⟩
    have hfit := (Every.ofKeepsP hinv.1).1 y hy' (inBlock_iff.mpr (hyn.trans hbn))
    have hP : P (roleAt v) y := hfit
    rw [he] at hP
    rcases hP with ⟨h1, h2, h3⟩ | ho
    · exact ⟨y, hy', hyn.trans hbn, h1, h2, h3⟩
    · have hy := hy'
      rw [hmain] at hy
      have := mainRib_nonRouting hy
      rw [ho.2.2] at this
      cases this

def e00 : Fin network.size := ⟨300, e00_lt⟩

theorem roleAt_e00' : roleAt (e00 : Nat) = .e00 := roleAt_e00

theorem redist_found : ((configAt snapshot 300).routingPolicies.find? redistName).isSome = true := by
  native_decide

/-- A route redistributed into BGP gives a candidate for its prefix. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {pol : RoutingPolicy} (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyz : y ∈ zs := collect_mem hzs' (Array.mem_toList_iff.mpr hx) (zs := #[y])
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hmem hzs hyz
  obtain ⟨y'', hy'', hn''⟩ := localBest_network p hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy''))
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hn''⟩

theorem states_nat (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- **The root**: `edge0_0` selects its own route for the destination. -/
theorem root_sel (hvc : ∀ l ∈ table.links, table.Vc l)
    (Y : network.system.States) (x : Input) (hx : Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q e00 false (Y e00)) :
    Q e00 true (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq e00 Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  have h := rc e00
  have hidx : network.routers[e00].index = 300 := h.index
  obtain ⟨-, -, p, hp, horig⟩ := h.base roleAt_e00'
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hidx, states_nat Y e00_lt] at hc
  obtain ⟨x0, hx0, hx0n, hx0b, hx0g, hx0p⟩ := hown.2 roleAt_e00'
  -- The redistribution of the connected route.
  have hcfg : network.routers[e00].config = configAt snapshot 300 := cfg_eq e00
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp redist_found
  have hrp : p.redistributionPolicy = some redistName := by
    have : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        bgpOrigination network.routers[e00].config p := by
      unfold bgpOrigination; split <;> simp
    rw [horig] at this
    simp at this
    exact this
  have hpol' : p.redistributionPolicy.bind network.routers[e00].config.routingPolicies.find? =
      some pol := by
    rw [hrp, hcfg]; exact hpol
  have ht := redist_vc p x0 hx0n hx0b hx0g hx0p
  rw [hpol, Option.get!_some] at ht
  obtain ⟨o, ho, y, rfl, hy⟩ := of_triple_ok ht
  rw [← hcfg] at ho
  obtain ⟨y', hy', hyn⟩ := originated_cand hc hpol' hx0 ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00).main)
      (Y e00).bgp cands).2 := by
    rw [hidx, states_nat Y e00_lt] at hres
    exact (Prod.ext_iff.mp hres).2
  have hbdst : b.network = FatTree.dst := by
    rw [hbn, hyn, redistribute_network ho, hx0n]
  refine ⟨b, hbest ▸ hb, hbdst, ?_⟩
  -- Every candidate of `edge0_0` is a route it originated.
  have hold : Every (FitsP blk (Pn 300)) (Y e00).main := by
    have := (states_inv hY 300).1
    rw [states_nat Y e00_lt] at this
    exact (Every.ofKeepsP this).1
  have hfits := bgpCandidates_fits (Q := POrig) (Pold := Pn 300) (Pk := Pn)
    (M := fun _ _ => False) hc
    h.announcements (by obtain ⟨p0, hp0, hagg⟩ := h.bgp; rw [hp0] at hp; cases hp; exact hagg)
    (fun name mech hnm pol hpol x hx hin => origin_e00 e00 roleAt_e00' p hp name mech hnm pol hpol x
      (by have : P (roleAt 300) x := hx; rw [roleAt_e00] at this; exact this) hin)
    (fun ip s hs => by rw [h.external] at hs; simp at hs)
    (fun l hl k _ => ((h.links l hl).2.2).1)
    (fun l hl k _ => ((h.links l hl).2.2.2.2).1)
    (fun l hl k hk x hx hin => by
      have := send_fits hvc e00 hl hk x hx hin
      rw [roleAt_e00'] at this
      exact this)
    hold (fun a ha => by rw [hx] at ha; simp at ha)
    (fun l hl => (Every.ofKeepsP (states_inv hY l.sender).1).1)
    (fun l hl => (Every.ofKeepsP (states_inv hY l.sender).1).2.2.1)
  obtain ⟨⟨a, ha, -⟩, -⟩ := hfits b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr hbdst)
  exact ⟨a, ha⟩

theorem bgp_of_deliver {s d : Role} (hd : deliverPair s d = true) {z : Route} (hz : P d z) :
    ∃ a, z.bgp = some a := by
  cases d with
  | e00 => cases s <;> simp [deliverPair] at hd
  | edge => exact hz.1
  | a0 | core | aggr => obtain ⟨⟨a, ha, -⟩, -⟩ := hz; exact ⟨a, ha⟩

theorem orig_of_P {r : Route} (hr : P .e00 r) (hb : ∃ a, r.bgp = some a) : POrig r := by
  rcases hr with ⟨h, -⟩ | h
  · obtain ⟨a, ha⟩ := hb; rw [h] at ha; cases ha
  · exact h

/-- **An edge**: once the sender selects a route for the destination and the receiver's own
main RIB resolves its neighbors, the receiver selects a route for the destination. -/
theorem edge_sel (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hs : l.sender < network.size)
    (hd : deliverPair (roleAt l.sender) (roleAt v) = true)
    (Y : network.system.States) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hprem : Q ⟨l.sender, hs⟩ true (Y ⟨l.sender, hs⟩))
    (hown : Q v false (Y v)) :
    Q v true (network.system.update v Y x) := by
  have hinv := inv_update hvc v Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨_, _, _, _, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  have h := rc v
  have hidx : network.routers[v].index = v := h.index
  obtain ⟨p, hp, -⟩ := h.bgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hidx, states_val Y v] at hc
  let u : Fin network.size := ⟨l.sender, hs⟩
  have hk : network.routers[l.sender]? = some network.routers[u] := getElem?_eq u
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs0 := hxs
  rw [states_nat Y hs] at hxs
  obtain ⟨r, hr, hrn, hrb⟩ := hprem
  have hrP : P (roleAt l.sender) r :=
    (Every.ofKeepsP (hY u).1).2.2.1 r hr (inBlock_iff.mpr hrn)
  have hpre : Pre (labOf l.sender v) r :=
    pre_of (fun _ => hrP) (fun he => orig_of_P (he ▸ hrP) hrb)
  have ht := link_vc hvc v hl r hrn hpre
  have hkind : (labOf l.sender v).kind = .deliver := by simp [labOf, hd]
  unfold Post Err at ht
  rw [hkind] at ht
  obtain ⟨e, he, z, hz, hzP, hznh⟩ := through_of_triple ht
  rw [← cfg_eq u] at he
  rw [← cfg_eq v] at hz
  have hls := h.links l hl
  obtain ⟨pu, hpu, -⟩ := (rc u).bgp
  have hexp : e ∈ xs := exports_mem_adv hxs hpu hls.2.2.1 hls.2.2.2.1 hr he
  have hresv : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hown.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 e hexp z hz
    hresv
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by
    rw [hidx, states_val Y v] at hres
    exact (Prod.ext_iff.mp hres).2
  have hbdst : b.network = FatTree.dst := by
    rw [hbn]
    have h1 : y.network = z.network := congrArg Prod.fst hyk
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
  have hb' : b ∈ st.bgpBest := hbest ▸ hb
  refine ⟨b, hb', hbdst, ?_⟩
  have hbP : P (roleAt v) b := (Every.ofKeepsP hinv.1).2.2.1 b hb' (inBlock_iff.mpr hbdst)
  exact bgp_of_deliver hd hbP

/-! ## The CB-graph -/

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, concl := false }) ++
    [{ router := e00, own := [false], concl := true }]

def edgesOf (v : Fin network.size) : List (Edge network.size Bool) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ deliverPair (roleAt l.sender) (roleAt v) = true then
      some { src := ⟨l.sender, h.1⟩, prem := true, dst := v, own := [false], concl := true }
    else none

def edges : List (Edge network.size Bool) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ hs : l.sender < network.size,
      deliverPair (roleAt l.sender) (roleAt v) = true ∧
      e = { src := ⟨l.sender, hs⟩, prem := true, dst := v, own := [false], concl := true } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, edgesOf,
    List.mem_filterMap] at he
  obtain ⟨v, l, hl, hsome⟩ := he
  split at hsome
  · rename_i h
    cases hsome
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases hsome

/-- The CB-graph of the network, from the verification conditions of the links. -/
def graph (hvc : ∀ l ∈ table.links, table.Vc l) :
    SystemCBGraph network.system (Quiet network) Bool ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, hs, -, rfl⟩ := mem_edges he
    intro h
    exact ((rc v).links l hl).2.1 (congrArg Fin.val h)
  inv_empty v := ⟨keepsBlockP_empty, allFwd_empty⟩
  inv_update v Y x hx hY := inv_update hvc v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact root_conn hvc v Y x hx hY
    · exact root_sel hvc Y x hx hY (hown false (by simp))
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨v, l, hl, hs, hd, rfl⟩ := mem_edges he
    exact edge_sel hvc v hl hs hd Y x hx hY hQ (hown false (by simp))

/-- Connectivity, by computation: in seven rounds every router's *sel* is derived. -/
def connCheck : Bool :=
  let c := closure roots edges 7
  (List.finRange network.size).all fun v => c.contains (v, true)

theorem connCheck_ok : connCheck = true := by native_decide

theorem connected_sel (v : Fin network.size) : Connected roots edges v true := by
  have h := connCheck_ok
  simp only [connCheck, List.all_eq_true, List.mem_finRange, true_implies,
    List.contains_iff_mem] at h
  exact connected_of_mem_closure (h v)

/-- **The property**, from the verification conditions of the links. -/
theorem reach_of (hvc : ∀ l ∈ table.links, table.Vc l) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine (graph hvc).eventuallyStable (fun v => ⟨keepsBlockP_empty, allFwd_empty⟩)
    ((List.finRange network.size).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact connected_sel v
  · intro Y _ hQ i
    have := hQ (i, true) (by simp)
    obtain ⟨r, hr, hn, -⟩ := this
    exact ⟨r, hr, hn⟩

end FatTree.Irregular.K20.Sol
