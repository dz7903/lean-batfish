import experiments.fattree.runs.trial.Edge
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-! The CB-graph of a fat tree under `plain`, and the property from its chains. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem mem_edges {C : Ctx} {N : Network} {e : Edge N.size Idx} (he : e ∈ edges C N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ hlt : l.sender < N.size,
      D C (asOf N v) = D C (asOf N l.sender) + 1 ∧
      e = { src := ⟨l.sender, hlt⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  unfold edges at he
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  unfold edgesOf at he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  split at hle
  · rename_i hlt
    split at hle
    · rename_i hD
      exact ⟨v, l, Array.mem_toList_iff.mp hl, hlt, hD, (Option.some.inj hle).symm⟩
    · cases hle
  · cases hle

/-- The CB-graph. -/
def graph (C : Ctx) (N : Network) (hc : AllFacts C N) (hs : N.stepCheck = true) :
    SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv := Inv C N
  Q := Q C N
  roots := roots C N
  edges := edges C N
  edge_ne e he := by
    obtain ⟨v, l, hl, hlt, _, rfl⟩ := mem_edges he
    have := ((hc.router v).choose_spec.2.links l hl).ne
    intro h
    exact this (congrArg Fin.val h)
  inv_empty v := inv_empty' v
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    exact inv_update' hc hs v Y hY
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact root_conn hc hs v Y
    · split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        exact root_sel hc hs _ rfl Y hY (hown .conn (by simp))
      · cases hr
  edge_update e he Y x hx hY hprem hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, l, hl, hlt, hD, rfl⟩ := mem_edges he
    exact edge_vc hc hs v hl hlt hD Y hY hprem (hown .conn (by simp))

/-- The routers whose predicate `sel` the property needs: the edge routers. -/
def targets (N : Network) : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => decide (FatTree.tier (FatTree.hostOf N i) = some 0)).map
    (·, .sel)

/-- A certificate: chains found by search (checked by `chainsOk`). -/
def cert (C : Ctx) (N : Network) (m : Nat) (f : Fin N.size × Idx) : List Chain :=
  findChains (roots C N) (edges C N) m f.1 f.2

/-- The chains check. -/
def chainsB (C : Ctx) (N : Network) (k : Nat) : Bool :=
  (targets N).all fun f => chainsOk (roots C N) (edges C N) k f.1 f.2 (cert C N (k + 1) f)

theorem reach_of_checks (N : Network) (C : Ctx) (hb : allB C N = true)
    (hs : N.stepCheck = true) (k : Nat) (hch : chainsB C N k = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ReachDespiteFailures.Requirement N) := by
  have hc := allFacts hb
  haveI : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)
  refine (graph C N hc hs).eventuallyStable_chains (fun v => inv_empty' v) (targets N) k
    (cert C N (k + 1)) ?_ _ ?_ (FatTree.bothWays N F) F hk ?_
  · intro f hf
    unfold chainsB at hch
    exact List.all_eq_true.mp hch f hf
  · intro Y _ hQ i hi
    have hmem : (i, Idx.sel) ∈ targets N := by
      unfold targets
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrd⟩ := (hQ _ hmem).1
    exact ⟨r, hr, hrd⟩
  · intro x hx
    unfold FatTree.bothWays at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l, hl, hlj⟩ := hF _ hij
    have hne : i ≠ j := by
      intro h
      have := ((hc.router i).choose_spec.2.links l hl).ne
      exact this (by rw [hlj, h])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

end FatTreeRF
