import experiments.fattree.runs.trial.Update
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# The CB-graph of a fat tree under the policy `plain`

* CB-roots: every router reaches `conn` in every update (its sessions' next hops resolve, and
  `edge0_0` has its server subnet in its main RIB); `edge0_0`, given `conn`, reaches `best`
  (it selects its own route).
* CB-edges: over each session from a router `u` to a router `v` one hop farther from
  `edge0_0`, `v`, given `conn`, reaches `best` once `u` is in `best`.

`best` says the router selects a route for the destination, all of whose selected routes are
shortest; with the invariant, those are valley-free.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

section
variable (N : Network) (e0 : Nat) (R0 C0 : Route)

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-roots: `conn` everywhere, and `best` at `edge0_0`. -/
def rootList : List (Root N.size Idx) :=
  (if h : e0 < N.size then [{ router := ⟨e0, h⟩, own := [.conn], concl := .best }] else []) ++
    (List.finRange N.size).map fun v => { router := v, own := [], concl := .conn }

/-- The CB-edges of router `v`: from each neighbor one hop closer to `edge0_0`. -/
def edgesAt (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if dist N l.sender + 1 == dist N v then
        some { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best }
      else none
    else none

def edgeList : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesAt N)

theorem mem_edgeList {e : Edge N.size Idx} (he : e ∈ edgeList N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ hu : l.sender < N.size,
      dist N v = dist N l.sender + 1 ∧
      e = { src := ⟨l.sender, hu⟩, prem := .best, dst := v, own := [.conn], concl := .best } := by
  simp only [edgeList, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  simp only [edgesAt, List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · rename_i hu
    split at he
    · rename_i hd
      simp only [Option.some.injEq] at he
      exact ⟨v, l, hl, hu, by simp at hd; omega, he.symm⟩
    · cases he
  · cases he

theorem inv_empty (v : Nat) : Inv N e0 R0 C0 v ({} : RouterState) := by
  constructor <;> simp

variable {N e0 R0 C0}

/-- **The CB-graph.** -/
def graph (G : GlobalFacts N e0 R0 C0) :
    SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv v x := Inv N e0 R0 C0 v.val x
  Q v i x := Q N e0 C0 v.val i x
  roots := rootList N e0
  edges := edgeList N
  edge_ne e he := by
    obtain ⟨v, l, hl, hu, _, rfl⟩ := mem_edgeList N he
    intro h
    have L := linkFacts_of ((G.routers v).links l hl)
    exact L.ne (congrArg Fin.val h)
  inv_empty v := inv_empty N e0 R0 C0 v.val
  inv_update v Y x hx hY := by
    subst hx
    exact inv_update G v Y hY
  root_update r hr Y x hx hY hown := by
    subst hx
    simp only [rootList, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with hr | ⟨v, rfl⟩
    · split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        exact root_update G ⟨e0, h⟩ rfl Y hY (hown .conn (by simp))
      · cases hr
    · exact conn_update G v Y
  edge_update e he Y x hx hY hsrc hown := by
    subst hx
    obtain ⟨v, l, hl, hu, hd, rfl⟩ := mem_edgeList N he
    exact edge_update G v hl hu hd Y hY (hown .conn (by simp)) hsrc

end

end FatTreeVF
