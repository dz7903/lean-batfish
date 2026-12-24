import experiments.fattree.runs.trial.Root
import experiments.fattree.runs.trial.Valley
import LeanBatfishLib.CBGraph.System
import experiments.fattree.spec.Properties.EdgeValleyFree

/-!
# The converges-before graph of the fat tree under `plain`, for the destination

Predicates: `conn` (the connected routes are in the main RIB) and `route` (the router selects a
shortest route for the destination, and only shortest ones). CB-roots: `conn` at every router,
from nothing; `route` at the origin, from its own `conn`. CB-edges: `route` of a router from
`route` of its parent (an aggregation router of pod 0 for the edge routers of pod 0 and the
cores, a core for the aggregation routers of the other pods, ...) and its own `conn`.
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

def rootsOf (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    ((List.finRange N.size).filter (fun v : Fin N.size => kindAt N v == .e0)).map
      (fun v => { router := v, own := [.conn], concl := .route })

def edgeOf (N : Network) (v : Fin N.size) : Option (Edge N.size Idx) :=
  if kindAt N v == .e0 then none else
  match parentLink N v with
  | none => none
  | some l => if h : l.sender < N.size then
      some { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.conn], concl := .route }
    else none

def edgesOf (N : Network) : List (Edge N.size Idx) := (List.finRange N.size).filterMap (edgeOf N)

/-- Every router other than the origin has a parent, of the kind before its own. -/
def parentCheck (N : Network) : Bool :=
  (List.finRange N.size).all fun v => kindAt N v == .e0 ||
    match parentLink N v with
    | some l => decide (l.sender < N.size) && l.sender != v.val &&
        kindAt N l.sender == parentKind (kindAt N v)
    | none => false

theorem mem_edgesOf {N : Network} {e : Edge N.size Idx} (he : e ∈ edgesOf N) :
    kindAt N e.dst ≠ .e0 ∧ ∃ l, parentLink N e.dst = some l ∧ ∃ h : l.sender < N.size,
      e = { src := ⟨l.sender, h⟩, prem := .route, dst := e.dst, own := [.conn], concl := .route } := by
  obtain ⟨v, -, hv⟩ := List.mem_filterMap.mp he
  unfold edgeOf at hv
  split at hv
  · cases hv
  · rename_i hk
    split at hv
    · cases hv
    · rename_i l hl
      split at hv
      · rename_i hs
        cases hv
        exact ⟨by simpa using hk, l, hl, hs, rfl⟩
      · cases hv

section
variable {N : Network} (hN : netCheck N = true) (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
  (ho : OriginVC N) (he0 : e0Check N = true) (hpc : parentCheck N = true)

theorem parent_of (hpc : parentCheck N = true) {v : Fin N.size} (hk : kindAt N v ≠ .e0) :
    ∃ l, parentLink N v = some l ∧ ∃ h : l.sender < N.size, l.sender ≠ v.val ∧
      kindAt N l.sender = parentKind (kindAt N v) := by
  simp only [parentCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq] at hpc
  have h := (hpc v).resolve_left hk
  split at h
  · rename_i l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact ⟨l, hl, h.1.1, h.1.2, h.2⟩
  · cases h

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

include hN hvc ho he0 hpc in
/-- **The CB-graph.** -/
def graph : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv v X := KeepsBlockP block (Pv N v) X
  Q v i X := Qv N v i X
  roots := rootsOf N
  edges := edgesOf N
  edge_ne e he := by
    obtain ⟨hk, l, hl, hs, he'⟩ := mem_edgesOf he
    obtain ⟨l', hl', -, hne, -⟩ := parent_of hpc hk
    rw [hl] at hl'; cases hl'
    rw [he']
    intro h
    exact hne (congrArg Fin.val h)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := by
    rw [hx]
    exact inv_update hN hvc (originOk_of ho) v Y hY
  root_update r hr Y x hx hY hown := by
    rw [hx]
    simp only [rootsOf, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, beq_iff_eq] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hk, rfl⟩
    · exact conn_update hN he0 v Y
    · exact root_update hN hvc ho he0 hk Y hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    rw [hx]
    obtain ⟨hk, l, hl, hs, he'⟩ := mem_edgesOf he
    rw [he'] at hsrc hown ⊢
    exact edge_update hN hvc (originOk_of ho) hk hl hs Y hY hsrc (hown .conn (by simp))

theorem conn_connected (v : Fin N.size) : Connected (rootsOf N) (edgesOf N) v .conn :=
  .root (Root.mk v [] Idx.conn) (by simp [rootsOf]) (by simp)

include hpc in
theorem route_connected : ∀ d, ∀ v : Fin N.size, dist (kindAt N v) = d →
    Connected (rootsOf N) (edgesOf N) v .route := by
  intro d
  induction d with
  | zero =>
    intro v hd
    have hk : kindAt N v = .e0 := by
      revert hd; cases kindAt N v <;> simp [dist]
    exact .root (Root.mk v [Idx.conn] Idx.route) (by simp [rootsOf, hk])
      (fun j hj => by simp at hj; subst hj; exact conn_connected v)
  | succ d ih =>
    intro v hd
    have hk : kindAt N v ≠ .e0 := by
      intro h; rw [h] at hd; simp [dist] at hd
    obtain ⟨l, hl, hs, _, hkl⟩ := parent_of hpc hk
    have he : (Edge.mk ⟨l.sender, hs⟩ Idx.route v [Idx.conn] Idx.route : Edge N.size Idx) ∈
        edgesOf N := by
      refine List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩
      have hk' : (kindAt N v == Kind.e0) = false := by simpa using hk
      simp [edgeOf, hk', hl, hs]
    refine .edge _ he (ih _ ?_) (fun j hj => by simp at hj; subst hj; exact conn_connected v)
    show dist (kindAt N l.sender) = d
    rw [hkl]
    revert hd hk
    cases kindAt N v <;> simp [dist, parentKind] <;> omega

end

theorem startsWith_of_tier {h : String} (ht : tier h = some 0) : h.startsWith "edge" = true := by
  unfold tier at ht
  split at ht
  · assumption
  · split at ht <;> (try split at ht) <;> simp_all

theorem kind_of_edge {h : String} (ht : tier h = some 0) :
    kindOf h = .e0 ∨ kindOf h = .ex ∨ kindOf h = .ep := by
  have hs := startsWith_of_tier ht
  unfold kindOf
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · simp [hs]

/-- **Valley-free edge routers, from the CB-graph.** -/
theorem eventuallyStable_edgeValleyFree {N : Network} (hN : netCheck N = true)
    (hvc : ∀ l ∈ (table N).links, (table N).Vc l) (ho : OriginVC N) (he0 : e0Check N = true)
    (hpc : parentCheck N = true) (T : TierFacts N) :
    N.system.EventuallyStable (Quiet N) N.init (EdgeValleyFree.Requirement N) := by
  refine (graph hN hvc ho he0 hpc).eventuallyStable (X := N.init) (fun _ => keepsBlockP_empty)
    ((List.finRange N.size).map fun v => (v, Idx.route)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact route_connected hpc _ v rfl
  · intro Y _ hQ
    have hR : ∀ v : Fin N.size, RouteQ N v (Y v) := fun v =>
      hQ (v, .route) (by simp)
    refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
    · obtain ⟨⟨r, hr, hrn, _⟩, _⟩ := hR i
      exact ⟨r, hr, hrn⟩
    · have hS := (hR i).2.1 r hr.1 hr.2
      have hk : kindAt N i = kindOf (hostOf N i) := by
        simp [kindAt, hostOf, getElem!_pos, i.isLt]
      unfold Sv at hS
      rcases kind_of_edge hi with h | h | h <;> rw [hk, h] at hS
      · exact vf_e0 hi hS
      · exact vf_ex T hi hS
      · exact vf_ep T hi hS

end FatTree.PlainVF
