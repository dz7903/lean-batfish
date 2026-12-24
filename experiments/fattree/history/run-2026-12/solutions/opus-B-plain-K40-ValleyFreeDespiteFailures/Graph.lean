import experiments.fattree.runs.trial.Liveness
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# The CB-graph, its chains, and the property

* CB-roots: `.m` at every router (nothing needed), `.q` at `o` (needs its own `.m`).
* CB-edges: over each session from `u` to `v` with `dist u + 1 = dist v`, `.q` of `u` gives
  `.q` of `v` (with `v`'s own `.m`).
* Chains (`cert`): for an edge router, one chain through each neighbor one hop closer to `o`,
  each continued greedily towards `o`; `chainsOk` checks that they are link-disjoint.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  LeanBatfish.Theory.IndexedCBGraph FatTree

section
variable (N : Network) (o : Fin N.size)

def rootsOf : List (Root N.size Idx) :=
  { router := o, own := [.m], concl := .q } ::
    (List.finRange N.size).map fun v => { router := v, own := [], concl := .m }

def edgesAt (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if dist N ⟨l.sender, h⟩ + 1 = dist N v then
        some { src := ⟨l.sender, h⟩, prem := .q, dst := v, own := [.m], concl := .q }
      else none
    else none

def edgesOf : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesAt N)

theorem mem_edgesOf {e : Edge N.size Idx} (he : e ∈ edgesOf N) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, ∃ hs : l.sender < N.size, e.src = ⟨l.sender, hs⟩ ∧
      dist N ⟨l.sender, hs⟩ + 1 = dist N e.dst ∧ e.prem = .q ∧ e.own = [.m] ∧ e.concl = .q := by
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  split at hle
  · rename_i hs
    split at hle
    · rename_i hd
      cases hle
      exact ⟨l, Array.mem_toList_iff.mp hl, hs, rfl, hd, rfl, rfl, rfl⟩
    · cases hle
  · cases hle

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

variable {N o}

/-- **The CB-graph.** -/
def graph (hN : netCheck N o = true) (hS : N.stepCheck = true) :
    SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N o
  Q := Q N o
  roots := rootsOf N o
  edges := edgesOf N
  edge_ne := by
    intro e he hsd
    obtain ⟨l, hl, hs, hsrc, _⟩ := mem_edgesOf N he
    obtain ⟨_, hne, _⟩ := linkCheck_spec ((routerFacts hN e.dst).links l hl)
    exact hne (hsrc ▸ hsd)
  inv_empty := fun v => inv_empty v
  inv_update := fun v Y x hx hY => inv_update hN v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    rcases List.mem_cons.mp hr with rfl | hr
    · exact root_q hN hS Y x hx hY (hown .m (by simp))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact root_m hN hS v Y x hx hY
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨l, hl, hs, hesrc, hd, hprem, hownl, hconcl⟩ := mem_edgesOf N he
    rw [hconcl]
    rw [hesrc, hprem] at hsrc
    exact edge_q hN hS hl hs hd Y x hx hY hsrc (hown .m (by simp [hownl]))

end

/-! ## Valley-free routes at edge routers -/

section
variable {N : Network} {o : Fin N.size}

def tierOf (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tierOfAs N a
  | _, _ => none

theorem mapM_tiers : ∀ (l : List AsSet) (L : List (Nat × Nat)),
    l.map (segLab N) = L.map (fun x => some (some x.1, x.2)) →
    l.mapM (tierOf (N := N)) = some (L.map (·.1))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: l, x :: L, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := mapM_tiers l L h.2
    have hs : tierOf (N := N) s = some x.1 := by
      have h1 := h.1
      unfold segLab at h1
      unfold tierOf
      split at h1
      · rename_i a hl hc
        simp only [hl, hc, Option.some.injEq, lab, Prod.mk.injEq] at h1 ⊢
        exact h1.1
      · cases h1
    simp [List.mapM_cons, hs, ih]

theorem valleyFree_of {v : Fin N.size} {r : Route} (hedge : FatTree.tier (hostOf N v) = some 0)
    (hd : dist N v ∈ [0, 2, 4]) (hc : Canonical N (dist N v) r.asPath) : ValleyFree N v r := by
  have hm := mapM_tiers (N := N) r.asPath.toList.reverse (canonD (dist N v)).reverse (by
    rw [List.map_reverse, List.map_reverse]
    unfold Canonical at hc
    rw [hc])
  refine ⟨((canonD (dist N v)).reverse.map (·.1)) ++ [0], ?_, ?_⟩
  · unfold pathTiers
    erw [hm]
    simp only [hedge]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h <;> rw [h]
    · exact ⟨[0], [], by decide, by decide, by decide⟩
    · exact ⟨[0, 1], [0], by decide, by decide, by decide⟩
    · exact ⟨[0, 1, 2], [1, 0], by decide, by decide, by decide⟩

theorem requirement_of (hN : netCheck N o = true) (Y : Fin N.size → RouterState)
    (hY : ∀ v, Inv N o v (Y v))
    (hQ : ∀ v, FatTree.tier (hostOf N v) = some 0 → Q N o v .q (Y v)) :
    EdgeValleyFreeDespiteFailures.Requirement N Y := by
  intro v hv
  have hq := hQ v hv
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr, hrd, _⟩ := hq.1
    exact ⟨r, hr, hrd⟩
  · have hg := (hY v).best r hr.1 hr.2
    exact valleyFree_of hv ((routerFacts hN v).edge hv) (hg.canon (hq.2 r hr.1 hr.2))

end

end FatTreeVF
