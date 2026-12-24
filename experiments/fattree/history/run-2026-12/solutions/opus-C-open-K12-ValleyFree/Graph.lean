import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.DelivProof
import experiments.fattree.runs.trial.Valley

/-!
# The CB-graph

Two converged predicates per router (`Idx`):

* `conn`: the router's main RIB resolves the addresses of its BGP neighbors (its connected
  routes are there), and holds its configured routes for the destination (`edge0_0`'s connected
  route). A CB-root at every router: one update gives it.
* `sel`: the router selects a BGP route for the destination, of the interface the delivering
  links start from (`delivPre`). A CB-root at `edge0_0` (its own route, given `conn`), and a
  CB-edge over every link that carries the destination (`carries`): `edge0_0` to the
  aggregation routers of pod 0, those to the cores and to the other edge routers of pod 0, the
  cores to the aggregation routers of the other pods, and those to their edge routers. Each
  edge needs the receiver's `conn`, to resolve the next hop.

The conditions on the links are `delivOk` (the solver, by classes).
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Reasoning
  LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] network snapshot hostAt

/-- The index of the converged predicates: `false` for `conn`, `true` for `sel`. -/
abbrev Idx := Bool

def Conn (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ c ∈ network.routers[v].base, c.network = FatTree.dst → c ∈ x.main)

def Sel (v : Fin network.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ IfaceSem (delivPre v) r

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | false => Conn v
  | true => Sel v

def e00 : Fin network.size := ⟨108, by rw [size_eq]; decide⟩

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := false }) ++
    [{ router := e00, own := [false], concl := true }]

def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ carries l.sender v = true then
      some { src := ⟨l.sender, h.1⟩, prem := true, dst := v, own := [false], concl := true }
    else none

def edges : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧ carries l.sender e.dst = true ∧
      e.prem = true ∧ e.own = [false] ∧ e.concl = true := by
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i h
    cases he
    exact ⟨l, Array.mem_toList_iff.mp hl, rfl, h.2, rfl, rfl, rfl⟩
  · cases he

theorem inBase {b a1 a2 a3 a4 a5 : Array Route} {c : Route} (hc : c ∈ b) :
    c ∈ b ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 :=
  Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hc))))

/-! ## The roots -/

theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) : Conn v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_of v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  constructor
  · intro l hl
    have h4 := (facts v).2.2.2.1
    unfold rf4 at h4
    obtain ⟨c, hc, hcp⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp h4 l hl)
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcp
    obtain ⟨⟨⟨⟨hnet, ha⟩, hm⟩, hnr⟩, hnf⟩ := hcp
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (inBase hc) hnr ha hm) hnf (by decide) hnet
  · intro c hc hcn
    have h5 := (facts v).2.2.2.2.1
    unfold rf5 at h5
    have h := Array.all_eq_true'.mp h5 c hc
    have hb : block c.network = true := by simp [block, hcn]
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ha⟩, hm⟩, hnr⟩, _⟩ := h
    rw [hmain]
    exact mem_mainRib_zero (inBase hc) hnr ha hm

theorem every_main {w : Fin network.size} {x : RouterState} (h : Inv w x) :
    Every (FitsP block (P w)) x.main := (Every.ofKeepsP h).1

theorem every_best {w : Fin network.size} {x : RouterState} (h : Inv w x) :
    Every (FitsP block (P w)) x.bgpBest := (Every.ofKeepsP h).2.2.1

set_option maxRecDepth 100000 in
/-- **`edge0_0` selects its own route** once its main RIB holds its connected route. -/
theorem root_sel (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network e00 x) (hY : ∀ w, Inv w (Y w)) (hc : Conn e00 (Y e00)) :
    Sel e00 (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := step_of e00 Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (procs e00).1
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hidx := idx e00
  have hold : network.states Y network.routers[e00].index = Y e00 := by
    rw [hidx]; exact states_eq Y 108 e00.isLt
  have hf := e00_facts
  have hr : network.routers[108]! = network.routers[e00] := rget e00
  -- The connected route of the destination.
  have hany := hf.2.2.2.2.2.2.2.1
  rw [hr] at hany
  obtain ⟨c0, hc0, hc0n⟩ := Array.any_eq_true'.mp hany
  simp only [beq_iff_eq] at hc0n
  have hc0m : c0 ∈ (Y e00).main := hc.2 c0 hc0 hc0n
  have h5 := (facts e00).2.2.2.2.1
  unfold rf5 at h5
  have h5 := Array.all_eq_true'.mp h5 c0 hc0
  have hb0 : block c0.network = true := by simp [block, hc0n]
  simp only [hb0, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at h5
  obtain ⟨⟨⟨⟨⟨⟨_, hnone⟩, _⟩, _⟩, _⟩, _⟩, hconn⟩ := h5
  -- Its redistribution.
  obtain ⟨pol, hpol⟩ := e00_pol
  obtain ⟨o, ho, z, rfl⟩ := of_triple_ok (e00_redistribute_some pol hpol c0 hc0n hnone hconn)
  obtain ⟨_, hcfg⟩ := config_eq e00
  have hpE : p = bgpE00 := by
    have := hf.2.2.1
    rw [hr, hp] at this
    exact Option.some.inj this
  subst hpE
  have hexp := hf.2.2.2.1
  rw [hr] at hexp
  have hy : Bgp.redistribute network.routers[e00].config bgpE00 pol .redistribute c0 = .ok (some z) := by
    rw [hcfg]; exact ho
  have hnm : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      (if network.routers[e00].config.exportBgpFromBgpRib then
        [(bgpE00.redistributionPolicy, OriginMechanism.redistribute),
          (bgpE00.independentNetworkPolicy, .network)]
      else [(bgpE00.redistributionPolicy, .redistribute)]) := by
    rw [hexp, hf.2.2.2.2.1]; simp
  have hpol' : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      network.routers[e00].config.routingPolicies.find? = some pol := by
    rw [hcfg]; exact hpol
  obtain ⟨c, hcm, hcn⟩ := bgpCandidates_originated hcands hnm hpol' (by rw [hold]; exact hc0m) hy
  have hzn : z.network = FatTree.dst := (redistribute_network hy).trans hc0n
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hcm
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings bgpE00)
      (Rib.ofRoutes (network.states Y network.routers[e00].index).main)
      (network.states Y network.routers[e00].index).bgp cands).2 := congrArg Prod.snd hsel
  have hbd : b.network = FatTree.dst := hbn.trans (hcn.trans hzn)
  refine ⟨b, hbest ▸ hb, hbd, ?_⟩
  -- Every candidate for the destination is a route of `edge0_0` with BGP attributes.
  have hext : network.routers[e00].externalPeers = #[] := by rw [← hr]; exact hf.2.2.2.2.2.2.1
  have hall := bgpCandidates_fits (Q := IfaceSem (5, [])) (Pold := P 108) (Pk := P) (M := M 108)
    hcands (rf3_parts e00).2.2.2.2.2.1 ((rf3_parts e00).2.2.2.2.2.2 _ hp)
    (fun name mech hnm pol hpol x hx hin => orig5 e00 rfl _ hp name mech hnm pol hpol x hx hin)
    (fun ip s hs => by rw [hext] at hs; simp at hs)
    (fun l hl _ _ => (link_facts e00 hl).2.1)
    (fun l hl _ _ => (link_facts e00 hl).2.2.2)
    (fun l hl k hk x hx hin => by
      have h := sendFitsPost e00 hl hk hx hin
      rcases (link_ok2 e00 hl).2 with h' | h'
      · exact absurd rfl h'
      · rw [h'] at h; exact h)
    (by rw [hold]; exact every_main (hY e00))
    (fun _ _ _ => trivial)
    (fun l hl => by rw [states_eq Y l.sender (sender_lt e00 hl)]; exact every_main (hY _))
    (fun l hl => by rw [states_eq Y l.sender (sender_lt e00 hl)]; exact every_best (hY _))
  have h := hall b (mem_selectBgp (Or.inr hb)) (by simp [InBlock, block, hbd])
  show IfaceSem (delivPre 108) b
  rw [hf.2.1]
  exact h

def dspec (u v : Nat) (s : Bgp.Session) : LinkSpec Iface :=
  { sender := u, receiver := v, session := s, label := delivPre u }

set_option maxRecDepth 100000 in
/-- **A CB-edge**: once the sender selects a route of its interface, and the receiver resolves
its neighbors, the receiver selects a route for the destination. -/
theorem edge_sel {e : Edge network.size Idx} (he : e ∈ edges) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Open network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hQ : Q e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Q e.dst j (Y e.dst)) :
    Q e.dst e.concl (network.system.update e.dst Y x) := by
  obtain ⟨l, hl, hsend, hcar, hprem, hownEq, hconcl⟩ := mem_edges he
  rw [hconcl]
  rw [hprem] at hQ
  rw [hownEq] at hown
  have hc : Conn e.dst (Y e.dst) := hown false (by simp)
  obtain ⟨r, hr, hrn, hrI⟩ := hQ
  have hlt := sender_lt e.dst hl
  have hsrc : e.src = ⟨l.sender, hlt⟩ := Fin.ext hsend.symm
  obtain ⟨st, hst, heq⟩ := step_of e.dst Y x hx
  have hinv : Inv e.dst st := heq ▸ inv_update e.dst Y x hx hY
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (procs e.dst).1
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some network.routers[e.src] := by
    rw [Array.getElem?_eq_getElem hlt, hsrc]; rfl
  -- The link delivers the sender's route.
  have hmemD : dspec l.sender e.dst.val l.session ∈ delivLinks :=
    List.mem_filterMap.mpr ⟨(l.sender, e.dst.val, l.session), mem_netLinks e.dst hl, by simp [hcar, dspec]⟩
  have hpre : IfaceSem (delivPre l.sender) r := hsend ▸ hrI
  have ht := delivOk _ hmemD r (fun q hq => by cases hq; exact hrn) hpre
  simp only [delivTable, xfer] at ht
  obtain ⟨e', hexp, z, himp, hz⟩ := through_of_triple ht
  have hcu : (network.routers[l.sender]!).config = network.routers[e.src].config := by
    rw [hsrc]; exact congrArg Router.config (rget ⟨l.sender, hlt⟩)
  have hcv : (network.routers[e.dst.val]!).config = network.routers[e.dst].config :=
    congrArg Router.config (rget e.dst)
  replace hexp : Bgp.exportRoute network.routers[e.src].config l.session.reverse r = .ok (some e') := by
    rw [← hcu]; exact hexp
  replace himp : Bgp.importRoute network.routers[e.dst].config l.session e' = .ok (some z) := by
    rw [← hcv]; exact himp
  -- The sender sends it.
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp (procs e.src).1
  have hsrcState : network.states Y l.sender = Y e.src := by
    rw [hsrc]; exact states_eq Y l.sender hlt
  have he'mem := exports_mem' hxs hpk (link_facts e.dst hl).2.1 (link_facts e.dst hl).2.2.1
    (by rw [hsrcState]; exact hr) hexp
  -- The receiver resolves its next hop.
  have hdstState : network.states Y network.routers[e.dst].index = Y e.dst := by
    rw [idx e.dst]; exact states_eq Y e.dst e.dst.isLt
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[e.dst].index).main) z = true := by
    unfold resolvedIn
    simp only [dspec] at hz
    rw [hz, hdstState]
    simp [hc.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e' he'mem z himp hres
  have hyn : y.network = FatTree.dst := by
    have h1 := congrArg Prod.fst hyk
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network himp).1, (exportRoute_network hexp).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[e.dst].index).main)
      (network.states Y network.routers[e.dst].index).bgp cands).2 := congrArg Prod.snd hsel
  have hbd : b.network = FatTree.dst := hbn.trans hyn
  refine ⟨b, hbest ▸ hb, hbd, ?_⟩
  -- It is a route of the receiver's interface.
  have hlf := link_ok e.dst hl
  simp only [linkFacts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    beq_iff_eq] at hlf
  have hv : e.dst.val ≠ 108 := by
    rcases hlf.1.1.2 with h | h
    · rw [hcar] at h; cases h
    · exact h
  have hdp : delivPre e.dst = ifaceOf e.dst := by
    rcases hlf.1.2 with h | h
    · exact absurd h hv
    · exact h
  rw [hdp]
  exact every_best hinv b (hbest ▸ hb) (by simp [InBlock, block, hbd])

/-! ## The CB-graph and its conclusion -/

/-- **The CB-graph of the network.** -/
def G : SystemCBGraph network.system (FatTree.Open network) Idx {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hsend, _⟩ := mem_edges he
    intro h
    apply (link_ok2 e.dst hl).1
    rw [hsend, h]
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact root_conn v Y x hx
    · simp only [List.mem_singleton] at h
      subst h
      exact root_sel Y x hx hY (hown false (by simp))
  edge_update e he Y x hx hY hQ hown := edge_sel he Y x hx hY hQ hown

/-- The predicates to reach: every router selects a route for the destination. -/
def targets : List (Fin network.size × Idx) := (List.finRange network.size).map fun v => (v, true)

/-- The predicates the roots and edges derive in 7 rounds include the targets (by computation). -/
theorem targets_closure : targets.all (fun f => decide (f ∈ closure roots edges 7)) = true := by
  native_decide

theorem targets_connected : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2 := by
  intro f hf
  exact connected_of_mem_closure (k := 7)
    (of_decide_eq_true (List.all_eq_true.mp targets_closure f hf))

theorem paths_of (i : Fin network.size) {r : Route} (h : P i r) : r.asPath.render ∈ pathsOf i := by
  unfold pathsOf
  by_cases hi : i.val = 108
  · have h' : IfaceSem (ifaceOf 108) r := hi ▸ h
    rw [hi, e00_facts.1] at *
    simp only [ite_true, List.mem_singleton]
    exact h'.2.1
  · obtain ⟨_, a, ha, hp, _⟩ : r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render ∈ (ifaceOf i).2 ∧ True := by
      unfold P at h
      have hk := kind_of i hi
      generalize ifaceOf i = j at h hk
      obtain ⟨k, S⟩ := j
      simp only at hk
      rcases hk with rfl | rfl
      · obtain ⟨hg, a, ha, hp, _⟩ := h; exact ⟨hg, a, ha, hp, trivial⟩
      · obtain ⟨hg, a, ha, hp, _⟩ := h; exact ⟨hg, a, ha, hp, trivial⟩
    have hk := kind_of i hi
    have hne : (ifaceOf i).1 ≠ 1 := by rcases hk with h | h <;> rw [h] <;> decide
    simp only [hne, ite_false]
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some]
    exact hp

/-- **The theorem**, from the CB-graph. -/
theorem valley_free_cb : network.system.EventuallyStable (FatTree.Open network) network.init
    (FatTree.ValleyFree.Requirement network) := by
  refine G.eventuallyStable (X := network.init) (fun _ => keepsBlockP_empty) targets
    targets_connected _ ?_
  intro Y hY hT i
  have hs : Sel i (Y i) := hT (i, true) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨r, hr, hrn, _⟩ := hs
  refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
  have hP : P i r' := every_best (hY i) r' hr'.1 (by simp [InBlock, block, hr'.2])
  exact valleyFree_of i (paths_of i hP)

end FatTree.Open.K12.Trial
