import experiments.fattree.runs.trial.Proof

/-! # The CB-graph of the network, and eventual stability from it -/

namespace FatTree.Open.K12.Trial

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  LeanBatfish.Theory.IndexedCBGraph Std.WP

theorem parse_orig : Regex.parse "(^| )4200000200$" = .ok reOrig :=
  parse_of_parsesTo (by native_decide)

/-- The routes of every interface were originated by `edge0_0`. -/
theorem fromOrigin_of_iface {ro : Role} {r : Route} (h : Iface ro r) : FromOrigin r := by
  cases ro with
  | e00 => exact Or.inl h.1
  | a0 => exact Or.inr ⟨reOrig, parse_orig, h.2.2.2.2.2.2⟩
  | core => exact Or.inr ⟨reOrig, parse_orig, h.2.2.2.2.2.2⟩
  | aggr => exact Or.inr ⟨reOrig, parse_orig, h.2.2.2.2.2.2⟩
  | edge => exact Or.inr ⟨reOrig, parse_orig, h.2.2.2⟩

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Open network) Pred ({} : RouterState) where
  Inv := Inv
  Q := Qf
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, hs, hdl, rfl⟩ := mem_edges he
    intro h
    exact ((facts v).links l hl).2.1 (congrArg Fin.val h)
  inv_empty := inv_empty
  inv_update := inv_update
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact conn_update v Y x hx hY
    · exact orig_update e00F rfl Y x hx
    · exact sel_root Y x hx hY (hown .orig (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨v, l, hl, hs, hdl, rfl⟩ := mem_edges he
    exact edge_step v l hl hs hdl Y x hx hY hsrc (hown .conn (by simp))

/-- What the CB-graph must reach: every router selects a route for `dst` that it sends. -/
def targets : List (Fin network.size × Pred) := (List.finRange network.size).map (·, .sel)

/-- The targets are connected to the roots: computed in 8 rounds. -/
theorem closure_ok : targets.all (fun t => decide (t ∈ closure roots edges 8)) = true := by
  native_decide

theorem targets_connected : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2 :=
  fun f hf => connected_of_mem_closure (of_decide_eq_true (List.all_eq_true.mp closure_ok f hf))

theorem requirement (Y : network.system.States) (hY : ∀ v, G.Inv v (Y v))
    (hQ : ∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) : ReachOrigin.Requirement network Y := by
  intro i
  obtain ⟨b, hb, hbn, _⟩ := hQ (i, .sel) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  refine ⟨⟨b, hb, hbn⟩, fun r ⟨hr, hrn⟩ => ?_⟩
  exact fromOrigin_of_iface ((Every.ofKeepsP (hY i).1).2.2.1 r hr (inBlock_iff.mpr hrn))

theorem reach : network.system.EventuallyStable (Open network) network.init
    (ReachOrigin.Requirement network) :=
  G.eventuallyStable (fun v => inv_empty v) targets targets_connected _ requirement

end FatTree.Open.K12.Trial
