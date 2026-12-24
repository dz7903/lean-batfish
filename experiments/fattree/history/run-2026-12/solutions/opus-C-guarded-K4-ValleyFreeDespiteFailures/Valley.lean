import experiments.fattree.runs.trial.Interfaces
import experiments.fattree.runs.trial.PathInv

/-!
# The interfaces hold only valley-free routes

An interface states the rendering of a route's AS path; the rendering gives the path
(`render_eq_list`), and the tiers of its ASes are checked by computation on the topology.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model

/-- The tiers of the path made of the ASes `ns` at router `i` (`pathTiers` for that path). -/
def tiersOf (i : Fin network.size) (ns : List Nat) : Option (List Nat) := do
  let ts ← (ns.map AsSet.single).reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => FatTree.tierOfAs network a
    | _, _ => none
  let t ← FatTree.tier (FatTree.hostOf network i)
  pure (ts ++ [t])

/-- Whether a list of tiers climbs, then descends. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- Whether the path of ASes `ns` at router `i` is valley-free. -/
def vfB (i : Fin network.size) (ns : List Nat) : Bool :=
  match tiersOf i ns with
  | some l => upThenDownB l
  | none => false

theorem valleyFree_of {i : Fin network.size} {r : Route} {ns : List Nat}
    (hp : r.asPath.toList = ns.map AsSet.single) (hc : vfB i ns = true) :
    FatTree.ValleyFree network i r := by
  unfold vfB at hc
  split at hc
  · rename_i l hl
    refine ⟨l, ?_, upThenDown_of hc⟩
    rw [← hl]
    unfold FatTree.pathTiers tiersOf
    rw [hp]; rfl
  · cases hc

/-- The AS paths of each interface, as lists of ASes. -/
def paths : Role → List (List Nat)
  | .e00 => [[]]
  | .a0 => [[4200000200]]
  | .c0 => [[4200000100, 4200000200]]
  | .c1 => [[4200000101, 4200000101, 4200000101, 4200000101, 4200000200]]
  | .g0 => [[4200100000, 4200000100, 4200000200], [4200100001, 4200000100, 4200000200]]
  | .g1 => [[4200100002, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200],
            [4200100003, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]]
  | .e01 => [[4200000100, 4200000200], [4200000101, 4200000101, 4200000101, 4200000101, 4200000200]]
  | .ed => [1, 2, 3].flatMap fun p =>
      [[4200000100 + 1000 * p, 4200100000, 4200000100, 4200000200],
       [4200000100 + 1000 * p, 4200100001, 4200000100, 4200000200],
       [4200000101 + 1000 * p, 4200100002, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200],
       [4200000101 + 1000 * p, 4200100003, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]]

/-- Every path of every interface is valley-free at its routers (topology). -/
theorem paths_vf : ∀ i : Fin network.size, ∀ ns ∈ paths (role i), vfB i ns = true := by
  native_decide

/-- The rendering of the path of ASes `ns`. -/
def rp (ns : List Nat) : String := " ".intercalate (ns.map toString)

theorem path_of_render {r : Route} {a : BgpAttrs} (hb : r.bgp = some a) (L : List (List Nat))
    (hL : ∀ ns ∈ L, ns ≠ []) {s : String} (hs : s ∈ L.map rp) (h : a.asPath.render = s) :
    ∃ ns ∈ L, r.asPath.toList = ns.map AsSet.single := by
  have : r.asPath = a.asPath := by simp [Route.asPath, hb]
  rw [this]
  obtain ⟨ns, hns, rfl⟩ := List.mem_map.mp hs
  exact ⟨ns, hns, render_eq_list _ ns (hL ns hns) h⟩

theorem mem_paths (ρ : Role) (r : Route) (h : P ρ r) :
    ∃ ns ∈ paths ρ, r.asPath.toList = ns.map AsSet.single := by
  rcases hb : r.bgp with _ | a
  · cases ρ <;> simp only [P, hb] at h
    exact ⟨[], by simp [paths], by simp [Route.asPath, hb]⟩
  · cases ρ <;> simp only [P, hb] at h
    · have hr := (AsPath.render_eq_empty_iff _).mp h.2.2.2.2.1
      exact ⟨[], by simp [paths], by simp [Route.asPath, hb, hr]⟩
    · exact path_of_render hb _ (by decide) (by decide) h.2.2.2.2.1
    · exact path_of_render hb _ (by decide) (by decide) h.2.2.2.2.1
    · exact path_of_render hb _ (by decide) (by decide) h.2.2.2.2.1
    · obtain hr | hr := h.2.2.2.2.2 <;> exact path_of_render hb _ (by decide) (by decide) hr
    · obtain hr | hr := h.2.2.2.2.2 <;> exact path_of_render hb _ (by decide) (by decide) hr
    · obtain hr | hr := h.2.2.2.2 <;> exact path_of_render hb _ (by decide) (by decide) hr
    · obtain hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr := h.2.2.2.2 <;>
        exact path_of_render hb _ (by decide) (by decide) hr

/-- **The interfaces hold only valley-free routes.** -/
theorem valleyFree_of_P (i : Fin network.size) (r : Route) (h : P (role i) r) :
    FatTree.ValleyFree network i r := by
  obtain ⟨ns, hns, hp⟩ := mem_paths _ r h
  exact valleyFree_of hp (paths_vf i ns hns)

end FatTree.Guarded.K4.Proof
