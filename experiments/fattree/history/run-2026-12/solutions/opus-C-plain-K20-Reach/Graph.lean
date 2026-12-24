import experiments.fattree.runs.trial.CB
import experiments.fattree.runs.trial.Dom

/-!
# The CB-graph of the network, and the property

`graph` assembles the invariant, the predicates, the roots and the edges into a
`SystemCBGraph`; `reach_of` concludes with `SystemCBGraph.eventuallyStable`, from the facts
checked on the network (structure, connectivity) and the verification conditions.
-/

namespace FatTree.PlainSol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP
open LeanBatfish.Theory.IndexedCBGraph

section
variable {N : Network} (s : Snapshot)

theorem mem_roots {r : Root N.size Pr} (hr : r ∈ roots N) :
    (r.own = [] ∧ r.concl = .conn) ∨ (role N r.router = .e00 ∧ r.own = [.conn] ∧ r.concl = .sel) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_filter,
    beq_iff_eq] at hr
  rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hv, rfl, rfl⟩

/-- **The CB-graph of the network.** -/
def graph (hst : structOk N = true) (hco : connStructOk N = true) (hcfg : ConfigsAt N s)
    (hvc : VCs N s) (horig : OrigOk N s) (hlive : OrigLive N s) :
    SystemCBGraph N.system (FatTree.Quiet N) Pr ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := roots N
  edges := edges N
  edge_ne := edge_ne N
  inv_empty _ := ⟨keepsBlockP_empty, allFwd_empty⟩
  inv_update v Y x hx hY := inv_update s hst hcfg hvc horig v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨_, hc⟩ | ⟨he, ho, hc⟩
    · rw [hc]; exact conn_update s hst hco hcfg hvc horig r.router Y x hx hY
    · rw [hc]
      exact sel_root s hst hcfg hvc horig hlive r.router he Y x hx hY
        (hown .conn (by rw [ho]; simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨_, _, _, _, hp, ho, hc⟩ := mem_edges N he
    rw [hc]
    rw [hp] at hprem
    exact sel_edge s hst hco hcfg hvc horig dom e he Y x hx hY hprem
      (hown .conn (by rw [ho]; simp))

/-- Every router's `sel` is connected in the graph, checked by computation. -/
def connB (N : Network) : Bool :=
  (List.finRange N.size).all fun v => decide ((v, Pr.sel) ∈ closure (roots N) (edges N) 6)

/-- **The property**, from the facts about the network. -/
theorem reach_of (hst : structOk N = true) (hco : connStructOk N = true) (hcfg : ConfigsAt N s)
    (hvc : VCs N s) (horig : OrigOk N s) (hlive : OrigLive N s) (hconn : connB N = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (Reach.Requirement N) := by
  refine (graph s hst hco hcfg hvc horig hlive).eventuallyStable (X := N.init)
    (fun _ => ⟨keepsBlockP_empty, allFwd_empty⟩)
    ((List.finRange N.size).map fun v => (v, Pr.sel)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    simp only [connB, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hconn
    exact connected_of_mem_closure (hconn v)
  · intro Y _ hQ i
    have := hQ (i, Pr.sel) (by simp)
    obtain ⟨⟨b, hb, hbn, _⟩, _⟩ := this
    exact ⟨b, hb, hbn⟩

end

/-! ## The configurations of a snapshot's network -/

section
variable (s : Snapshot) (m : String → Bool)

/-- Hostnames tell the configurations apart, and the routers are the configurations in order. -/
def hostsB : Bool :=
  (List.range (Network.ofSnapshot s m).size).all fun i => decide (i < s.configs.size) &&
    uniqueHost s (s.configs[i]!.hostname) &&
    (Network.ofSnapshot s m).routers[i]!.config.hostname == s.configs[i]!.hostname

theorem configsAt_of (h : hostsB s m = true) : ConfigsAt (Network.ofSnapshot s m) s := by
  intro i hi
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlt, hu⟩, hn⟩ := h
  have hmem := config_mem_of_ofSnapshot s (m := m) ⟨i, hi⟩
  have e1 : s.configs[i]! = s.configs[i] := getElem!_pos s.configs i hlt
  have e2 : (Network.ofSnapshot s m).routers[i]! = (Network.ofSnapshot s m).routers[i] :=
    getElem!_pos _ i hi
  rw [e1] at hu hn
  rw [e2] at hn
  rw [configAt_eq, e1]
  exact config_eq_of_hostname s hmem hlt hu hn

end

/-! ## `edge0_0`'s redistribution -/

section
variable {N : Network} {s : Snapshot} (E : Nat) (R : String) (polR : RoutingPolicy)

theorem bgp_names (he_idx : ∀ v : Fin N.size, role N v = .e00 → v.val = E)
    (hnames : (N.routers[E]!.bgp.map fun p => (p.redistributionPolicy, p.independentNetworkPolicy))
      = some (some R, none))
    {v : Fin N.size} (he : role N v = .e00) {p : BgpProcess} (hp : N.routers[v].bgp = some p) :
    p.redistributionPolicy = some R ∧ p.independentNetworkPolicy = none := by
  have hv := he_idx v he
  have e : N.routers[E]! = N.routers[v] := by
    rw [← hv]; exact getElem!_pos N.routers v.val v.isLt
  rw [e, hp] at hnames
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnames
  exact hnames

theorem origOk_of (he_idx : ∀ v : Fin N.size, role N v = .e00 → v.val = E)
    (hnames : (N.routers[E]!.bgp.map fun p => (p.redistributionPolicy, p.independentNetworkPolicy))
      = some (some R, none))
    (hrib : (configAt s E).exportBgpFromBgpRib = true)
    (hpolR : (configAt s E).routingPolicies.find? R = some polR)
    (hfits : ∀ (p : BgpProcess) (x : Route), x.network = dst → x.bgp = none →
      x.generated = false → x.metric = 0 →
      Triple (Bgp.redistribute (configAt s E) p polR .redistribute x) True
        (fun o => ∀ z, o = some z → POrigin z ∧ ∃ a, z.bgp = some a) (fun _ => True)) :
    OrigOk N s := by
  intro v he p hp name mech hmem pol hpol x hx hb hg hm
  have hv := he_idx v he
  obtain ⟨h1, h2⟩ := bgp_names E R he_idx hnames he hp
  rw [hv] at hmem hpol ⊢
  unfold bgpOrigination at hmem
  rw [hrib] at hmem
  simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h1] at hpol
    simp only [Option.bind_some] at hpol
    rw [hpolR] at hpol
    cases hpol
    exact hfits p x hx hb hg hm
  · rw [h2] at hpol; cases hpol

theorem origLive_of (he_idx : ∀ v : Fin N.size, role N v = .e00 → v.val = E)
    (hnames : (N.routers[E]!.bgp.map fun p => (p.redistributionPolicy, p.independentNetworkPolicy))
      = some (some R, none))
    (hpolR : (configAt s E).routingPolicies.find? R = some polR)
    (hlive : ∀ (p : BgpProcess) (x : Route), Origin0 x →
      Triple (Bgp.redistribute (configAt s E) p polR .redistribute x) True
        (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False)) :
    OrigLive N s := by
  intro v he p hp
  have hv := he_idx v he
  obtain ⟨h1, _⟩ := bgp_names E R he_idx hnames he hp
  refine ⟨polR, ?_, fun x hx => ?_⟩
  · rw [h1, hv]; exact hpolR
  · rw [hv]; exact hlive p x hx

end

end FatTree.PlainSol
