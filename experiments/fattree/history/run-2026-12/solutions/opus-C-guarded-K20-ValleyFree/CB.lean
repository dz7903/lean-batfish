import experiments.fattree.runs.trial.Graph
import experiments.fattree.spec.Properties.ValleyFree

/-!
# The CB-graph of the network, and the theorem
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Theory IndexedCBGraph

attribute [local irreducible] snapshot network

/-- The CB-roots: every router reaches `base`; `edge0_0` reaches `sel` from its `base`. -/
def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .base }) ++
    [{ router := e00F, own := [.base], concl := .sel }]

/-- The CB-edges into router `v`: from each neighbor that delivers it the destination. -/
def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  (R v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if delivers (roleOf l.sender) (roleOf v.val) then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.base], concl := .sel }
      else none
    else none

def edges : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v l, ∃ hl : l ∈ (R v).bgpLinks, delivers (roleOf l.sender) (roleOf v.val) = true ∧
      e = { src := senderOf hl, prem := .sel, dst := v, own := [.base], concl := .sel } := by
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  have hl := Array.mem_toList_iff.mp hl
  split at he
  · split at he
    · rename_i hd
      cases he
      exact ⟨v, l, hl, hd, rfl⟩
    · cases he
  · cases he

/-- The CB-graph. -/
def G : SystemCBGraph network.system (FatTree.Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, _, rfl⟩ := mem_edges he
    intro h
    exact sender_ne hl (congrArg Fin.val h)
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    simp only [FatTree.Quiet] at hx
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨v, _, rfl⟩ | rfl
    · exact root_base v Y
    · exact root_sel Y hY (hown .base (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    simp only [FatTree.Quiet] at hx
    subst hx
    obtain ⟨v, l, hl, hd, rfl⟩ := mem_edges he
    exact edge_sel v l hl hd Y hY hsrc (hown .base (by simp))

/-! ## Connectivity -/

/-- How far a role is from the origin. -/
def depth : Role → Nat
  | .e00 => 0
  | .a0 => 1
  | .c | .e0 => 2
  | .ap => 3
  | .ep => 4

theorem depth_succ {s d : Role} (h : delivers s d = true) : depth d = depth s + 1 := by
  cases s <;> cases d <;> simp_all [delivers, depth]

theorem conn_base (v : Fin network.size) : Connected roots edges v .base :=
  .root ({ router := v, concl := Idx.base } : Root network.size Idx)
    (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)) (by simp)

theorem parent (v : Fin network.size) (h : roleOf v.val ≠ .e00) :
    ∃ l ∈ (R v).bgpLinks, ∃ hs : l.sender < network.size,
      delivers (roleOf l.sender) (roleOf v.val) = true := by
  have hp := List.all_eq_true.mp parentsOk_ok v (List.mem_finRange v)
  simp only [Bool.or_eq_true, beq_iff_eq, Array.any_eq_true', Bool.and_eq_true,
    decide_eq_true_eq] at hp
  rcases hp with h' | ⟨l, hl, hs, hd⟩
  · exact absurd h' h
  · rw [getElem!_eq] at hl
    exact ⟨l, hl, hs, hd⟩

theorem conn_sel : ∀ d (v : Fin network.size), depth (roleOf v.val) = d →
    Connected roots edges v .sel := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have he : roleOf v.val = .e00 := by
      revert hv; cases roleOf v.val <;> simp [depth]
    have := eq_e00F he
    subst this
    exact .root ({ router := e00F, own := [Idx.base], concl := Idx.sel } : Root network.size Idx)
      (by simp [roots])
      (by intro j hj; simp at hj; subst hj; exact conn_base e00F)
  | succ d ih =>
    intro v hv
    by_cases he : roleOf v.val = .e00
    · rw [he] at hv; simp [depth] at hv
    · obtain ⟨l, hl, hs, hd⟩ := parent v he
      have hmem : { src := ⟨l.sender, hs⟩, prem := .sel, dst := v, own := [.base], concl := .sel }
          ∈ edges := by
        refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_filterMap.mpr
          ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩⟩
        simp [hs, hd]
      exact .edge _ hmem (ih ⟨l.sender, hs⟩ (by show depth (roleOf l.sender) = d; have := depth_succ hd; omega))
        (by intro j hj; simp at hj; subst hj; exact conn_base v)

/-! ## The theorem -/

/-- The routers' selections in the converged states: every router selects a route for the
destination, and each is valley-free, since it is in the router's interface. -/
theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ v, QSel (Y v)) : FatTree.ValleyFree.Requirement network Y := by
  intro i
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨y, hy, hyn, _⟩ := hQ i
    exact ⟨y, hy, hyn⟩
  · have hin : InBlock blk r := by simp [InBlock, blk, hr.2]
    exact valleyFree_of_PR ((Every.ofKeepsP (hY i)).2.2.1 r hr.1 hin)

theorem valley_free :
    network.system.EventuallyStable (FatTree.Quiet network) network.init
      (FatTree.ValleyFree.Requirement network) :=
  @SystemCBGraph.eventuallyStable _ _ _ _ _ (inferInstanceAs (DecidableEq RouterState)) G
    network.init (fun _ => keepsBlockP_empty)
    ((List.finRange network.size).map fun v => (v, Idx.sel))
    (by
      intro f hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact conn_sel _ v rfl)
    _ (fun Y hY hQ => requirement Y hY fun v =>
      hQ (v, .sel) (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

end FatTree.Guarded.K20.Sol
