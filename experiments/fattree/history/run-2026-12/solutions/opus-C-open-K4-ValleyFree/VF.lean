import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# Valley-free routes from their interfaces

A route of a router's interface has an AS path that renders as one of the interface's strings.
Each string is the rendering of a list of AS numbers (`parse`), so the path is that list
(`AsPath.render_eq_ofList`), and its tiers are computed from the AS numbers alone (`vfB`, by
computation on the topology).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- A list of tiers that climbs then descends, by computation. -/
def upThenDownB (t : List Nat) : Bool :=
  (List.range (t.length + 1)).any fun k =>
    decide ((t.take k).Pairwise (· ≤ ·)) && decide ((t.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {t : List Nat} (h : upThenDownB t = true) : FatTree.UpThenDown t := by
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨t.take k, t.drop k, (List.take_append_drop k t).symm, hk.1, hk.2⟩

/-- The tier of a segment of a path, given by its ASes and whether it is a confederation. -/
def segTier (x : List Nat × Bool) : Option Nat :=
  match x.1, x.2 with
  | [a], false => FatTree.tierOfAs network a
  | _, _ => none

/-- The tiers along a path of AS numbers, at router `i`. -/
def tiersL (i : Fin network.size) (l : List Nat) : Option (List Nat) := do
  let ts ← (l.map fun a => ([a], false)).reverse.mapM segTier
  let t ← FatTree.tier (FatTree.hostOf network i)
  pure (ts ++ [t])

/-- The path of AS numbers `l` is valley-free at router `i`, by computation. -/
def vfB (i : Fin network.size) (l : List Nat) : Bool :=
  match tiersL i l with
  | some t => upThenDownB t
  | none => false

/-- The AS numbers of a rendered path. -/
def parse (s : String) : List Nat :=
  if s = "" then [] else (s.splitOn " ").map String.toNat!

theorem pathTiers_eq (i : Fin network.size) (r : Route) (l : List Nat)
    (h : r.asPath.toList.map (fun s => (s.asns.toList, s.confederation)) =
      l.map fun a => ([a], false)) :
    FatTree.pathTiers network i r = tiersL i l := by
  unfold FatTree.pathTiers tiersL
  rw [← h, ← List.map_reverse, List.mapM_map]
  rfl

theorem vf_of (i : Fin network.size) (r : Route) (s : String) (hs : r.asPath.render = s)
    (hc : " ".intercalate ((parse s).map toString) = s) (hv : vfB i (parse s) = true) :
    FatTree.ValleyFree network i r := by
  have hp : r.asPath.toList.map (fun s => (s.asns.toList, s.confederation)) =
      (parse s).map fun a => ([a], false) := by
    by_cases hl : parse s = []
    · rw [hl] at hc ⊢
      have he : r.asPath = #[] := by
        rw [← AsPath.render_eq_empty_iff, hs, ← hc]; rfl
      simp [he]
    · exact AsPath.render_eq_ofList hl (hs.trans hc.symm)
  unfold vfB at hv
  split at hv
  · rename_i t ht
    exact ⟨t, (pathTiers_eq i r _ hp).trans ht, upThenDown_of hv⟩
  · cases hv

theorem mem_of_InS {s : String} : ∀ {l : List String}, InS s l → s ∈ l
  | [], h => h.elim
  | x :: xs, h => by
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_InS h)

/-- Every rendering of every interface is a valley-free path of AS numbers. -/
theorem iface_chk : (List.finRange network.size).all (fun i => (iface i.val).1.all fun s =>
    " ".intercalate ((parse s).map toString) == s && vfB i (parse s)) = true := by
  native_decide

/-- The routes of a router's interface are valley-free. -/
theorem vf_of_P (i : Fin network.size) (r : Route) (h : P i.val r) :
    FatTree.ValleyFree network i r := by
  have hall := List.all_eq_true.mp iface_chk i (List.mem_finRange i)
  have key : ∀ s ∈ (iface i.val).1, r.asPath.render = s → FatTree.ValleyFree network i r := by
    intro s hs hrs
    have := List.all_eq_true.mp hall s hs
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact vf_of i r s hrs this.1 this.2
  rcases h with ⟨a, ha, hin, -⟩ | ⟨h12, hb, -⟩
  · refine key _ (mem_of_InS hin) ?_
    simp [Route.asPath, ha]
  · refine key "" (by rw [h12]; simp [iface]) ?_
    simp [Route.asPath, hb, AsPath.render]

end FatTree.Open.K4.Sol
