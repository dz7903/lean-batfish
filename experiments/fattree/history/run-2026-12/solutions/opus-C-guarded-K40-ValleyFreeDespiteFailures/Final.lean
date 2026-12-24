import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.VF
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# The CB-graph of the fat tree, and the property

`graph` is the `SystemCBGraph` of the fat tree, with the invariant of `Inv`, the predicates of
`Graph`, and its verification conditions. Its targets are the `sel` predicates of the edge
routers. Each ends 20 link-disjoint chains (found by `findChains`, checked by `chainsOk` with
`native_decide`), so `eventuallyStable_chains` gives eventual stability when any 19 links fail.
The requirement follows from the invariant (valley-free routes, `vf_role`) and the targets
(every edge router selects a route).
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The targets: every edge router selects a route. -/
def targetsOf (M : Network) : List (Fin M.size × Idx) :=
  ((List.finRange M.size).filter fun i => tier (hostOf M i) == some 0).map (·, 2)

/-- The CB-edges into each router, by their positions. -/
def predMap {n : Nat} (E : List (Edge n Idx)) : Std.HashMap Nat (Array Nat) :=
  E.zipIdx.foldl (fun m (e, j) => m.alter e.dst.val fun o => some ((o.getD #[]).push j)) {}

/-- A chain back from the CB-edge at position `j` to `edge0_0`, following the first CB-edge into
each router. -/
def back {n : Nat} (E : Array (Edge n Idx)) (pm : Std.HashMap Nat (Array Nat)) :
    Nat → Nat → List Nat → List Nat
  | 0, j, acc => j :: acc
  | f + 1, j, acc =>
    match E[j]? with
    | none => j :: acc
    | some e =>
      if e.src.val = e00 then j :: acc else
      match (pm.getD e.src.val #[])[0]? with
      | some j' => back E pm f j' (j :: acc)
      | none => j :: acc

/-- The chains of router `w`: one back from each CB-edge into it, from the CB-root `sel` of
`edge0_0` (the last root). `edge0_0` needs no link: its chains are the root alone. Not trusted: `chainsOk` checks them. -/
def chainsTo {n : Nat} (E : Array (Edge n Idx)) (pm : Std.HashMap Nat (Array Nat)) (w : Nat) :
    List Chain :=
  if w = e00 then List.replicate 20 { root := n + 1, edges := [] } else
  (pm.getD w #[]).toList.map fun j => { root := n + 1, edges := back E pm 6 j [] }

/-- The certificate of each target. -/
def certOf (M : Network) (f : Fin M.size × Idx) : List Chain :=
  chainsTo (edges M).toArray (predMap (edges M)) f.1.val

/-- The check of the chains, with the CB-graph and its index computed once. -/
def chainsB (M : Network) : Bool :=
  let R := roots M
  let E := edges M
  let EA := E.toArray
  let pm := predMap E
  (targetsOf M).all fun f => chainsOk R E 19 f.1 f.2 (chainsTo EA pm f.1.val)

theorem chainsB_ok : chainsB N = true := by native_decide

/-! ## Valley-free routes from the interfaces -/

/-- The codes of a string. -/
def codes (s : String) : List Nat := s.toList.map Char.toNat

/-- The tier patterns of each role's interface, and the checks that the interfaces' languages
are within them. -/
def vfB (M : Network) : Bool :=
  Cre.incl (.word []) (patsCre M [[]]) &&
  Cre.incl (.word (codes "4200000200")) (patsCre M [[0]]) &&
  Cre.incl (findCre reCore) (patsCre M [[1, 0], [1, 1, 1, 1, 0]]) &&
  Cre.incl (findCre reAggrP) (patsCre M [[2, 1, 0], [2, 1, 1, 1, 1, 0]]) &&
  Cre.incl (findCre reEdge0) (patsCre M [[1, 0], [1, 1, 1, 1, 0]]) &&
  Cre.incl (findCre reEdgeP) (patsCre M [[1, 2, 1, 0], [1, 2, 1, 1, 1, 1, 0]]) &&
  [0, 1, 2].all (fun u => (asesOf M u).all fun a => tierOfAs M a == some u)

theorem vfB_ok : vfB N = true := by native_decide

theorem regexes_ok : (reCore.dropEmpty.repFree && reCore.dropEmpty.anchorsSafe &&
    reAggrP.dropEmpty.repFree && reAggrP.dropEmpty.anchorsSafe &&
    reEdge0.dropEmpty.repFree && reEdge0.dropEmpty.anchorsSafe &&
    reEdgeP.dropEmpty.repFree && reEdgeP.dropEmpty.anchorsSafe) = true := by native_decide

section
variable {M : Network} (hM : M = N)
include hM

theorem vfB_M : vfB M = true := hM ▸ vfB_ok

omit hM in
theorem lang_render {r : Route} {re : Regex} (h : Regex.find re r.asPath.render = true)
    (hrep : re.dropEmpty.repFree = true) (hsafe : re.dropEmpty.anchorsSafe = true) :
    (findCre re).lang r.asPath.render.toList :=
  (find_iff_findCre re _ (AsPath.plain_render _) hrep hsafe).mp h

/-- **A route of a router's interface is valley-free.** -/
theorem vf_role (i : Fin M.size) {r : Route} (hr : PI i.val r) : ValleyFree M i r := by
  have hv := vfB_M hM
  have hre := regexes_ok
  simp only [vfB, Bool.and_eq_true] at hv
  simp only [Bool.and_eq_true] at hre
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, htier⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨r2a, r2b⟩, r3a⟩, r3b⟩, r4a⟩, r4b⟩, r5a⟩, r5b⟩ := hre
  have htier' : ∀ u ∈ [0, 1, 2], ∀ a ∈ asesOf M u, tierOfAs M a = some u := by
    intro u hu a ha
    have := List.all_eq_true.mp htier u hu
    have := List.all_eq_true.mp this a ha
    simpa using this
  have hti := tier_role hM i
  have hle := role_le hM i
  unfold PI at hr
  generalize role i.val = ρ at hr hti hle
  match ρ, hle with
  | 0, _ =>
    have hL : (Cre.word []).lang r.asPath.render.toList := by
      show r.asPath.render.toList.map Char.toNat = []
      rw [hr.1]; rfl
    exact valleyFree_of_lang hL h0 hti htier' (by decide)
  | 1, _ =>
    have hL : (Cre.word (codes "4200000200")).lang r.asPath.render.toList := by
      show r.asPath.render.toList.map Char.toNat = codes "4200000200"
      rw [hr.2.2.1]; rfl
    exact valleyFree_of_lang hL h1 hti htier' (by decide)
  | 2, _ => exact valleyFree_of_lang (lang_render hr.2.2.1 r2a r2b) h2 hti htier' (by decide)
  | 3, _ => exact valleyFree_of_lang (lang_render hr.2.2.1 r3a r3b) h3 hti htier' (by decide)
  | 4, _ => exact valleyFree_of_lang (lang_render hr.2.2.1 r4a r4b) h4 hti htier' (by decide)
  | 5, _ => exact valleyFree_of_lang (lang_render hr.2.2.1 r5a r5b) h5 hti htier' (by decide)

/-- **The CB-graph of the fat tree.** -/
def graph : SystemCBGraph M.system (Quiet M) Idx ({} : RouterState) where
  Inv v x := Inv v.val x
  Q := Q M
  roots := roots M
  edges := edges M
  edge_ne e he := by
    obtain ⟨v, l, hl, hlt, _, rfl⟩ := mem_edges he
    intro h
    have := (link_facts hM hl).2.1
    exact this (congrArg Fin.val h)
  inv_empty v := inv_empty v.val
  inv_update v Y x hx hY := inv_update hM v Y x hx hY
  root_update r hr Y x hx hY hown := by
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact root_conn hM v Y x hx hY
    · split at hr
      · rename_i h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact root_orig hM rfl Y x hx hY
        · exact root_sel hM rfl Y x hx hY (hown 1 (by simp))
      · cases hr
  edge_update e he Y x hx hY hprem hown := by
    have := (mem_edges he)
    obtain ⟨_, _, _, _, _, he'⟩ := this
    have hp : e.prem = 2 := by rw [he']
    have hc : e.concl = 2 := by rw [he']
    rw [hc]
    rw [hp] at hprem
    exact edge_sel hM he Y x hx hY hprem hown

theorem chainsB_M : chainsB M = true := hM ▸ chainsB_ok

theorem hcert : ∀ f ∈ targetsOf M,
    chainsOk (graph hM).roots (graph hM).edges 19 f.1 f.2 (certOf M f) = true := by
  have h := chainsB_M hM
  simp only [chainsB] at h
  exact List.all_eq_true.mp h

/-- **The property, for the fat tree.** -/
theorem main (F : List (Fin M.size × Fin M.size)) (hF : ∀ l ∈ F, Link M l.1 l.2)
    (hk : F.length ≤ 19) :
    M.system.EventuallyStableExcept (bothWays M F) (Quiet M) M.init
      (ValleyFreeDespiteFailures.Requirement M) := by
  refine (graph hM).eventuallyStable_chains (X := M.init) (fun v => inv_empty v.val)
    (targetsOf M) 19 (certOf M) (hcert hM) _ ?_ (bothWays M F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, 2) ∈ targetsOf M := by
        unfold targetsOf
        refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
        simpa [IsEdge] using hi
      obtain ⟨y, hy, hyn, _⟩ := hQ _ hmem
      exact ⟨y, hy, hyn⟩
    · have := (Every.ofKeepsP (hY i).1).2.2.1 r hr.1 (inBlock_iff.mpr hr.2)
      exact vf_role hM i this
  · intro x hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    have hne : j ≠ i := by
      intro h
      have := (link_facts hM hl).2.1
      exact this (by rw [hls, h])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩

end

end VF40
