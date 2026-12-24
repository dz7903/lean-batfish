import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# The fat tree's AS graph: distances, walks and tier shapes

The routers' distances (in BGP hops) to `edge0_0`, computed, and AS paths that are walks of the
AS graph ending at `edge0_0`'s AS (`WalkFrom`). The walks are checked one session at a time
(`LocalOk`): along a link a router is at most one hop farther than its neighbor, and when it is
exactly one hop farther the tiers of its shortest walks are those of the neighbor's, after the
neighbor's own tier (`shape`). So a walk whose length is the distance of its start has the
start's `shape` as tiers.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- The index of `edge0_0`. -/
def o : Nat := 300

/-- The AS of router `i`. -/
def asv (i : Nat) : Nat :=
  (((network.routers[i]?).bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The routers router `i` reads over BGP. -/
def nbrs (i : Nat) : List Nat :=
  ((network.routers[i]?).map (·.bgpLinks.toList.map (·.sender))).getD []

/-- One round of relaxation of the distances. -/
def relax (d : Array Nat) : Array Nat :=
  (Array.range d.size).map fun i =>
    (nbrs i).foldl (fun m u => min m (d.getD u 1000 + 1)) (d.getD i 1000)

/-- The distances to `edge0_0`, in BGP hops. -/
def distArr : Array Nat :=
  Nat.repeat relax 12 ((Array.replicate network.size 1000).set! o 0)

def dist (i : Nat) : Nat := distArr.getD i 1000

/-- Router of each AS. -/
def asIdx : Std.HashMap Nat Nat :=
  (List.range network.size).foldl (fun m i => m.insert (asv i) i) {}

def asDist (a : Nat) : Nat := dist (asIdx.getD a 100000)

/-- One round of the computation of shapes: a router's shape is its parent's tier then the
parent's shape. -/
def shapeRound (s : Array (List (Option Nat))) : Array (List (Option Nat)) :=
  (Array.range s.size).map fun i =>
    if i = o then [] else
    match (nbrs i).find? (fun u => dist u + 1 == dist i) with
    | some u => tierOfAs network (asv u) :: s.getD u []
    | none => []

def shapeArr : Array (List (Option Nat)) :=
  Nat.repeat shapeRound 12 (Array.replicate network.size [])

/-- The tiers along the shortest walks from the router of AS `a`. -/
def shape (a : Nat) : List (Option Nat) := shapeArr.getD (asIdx.getD a 100000) []

/-- The local condition of one step of a walk, from AS `b` to AS `c`. -/
def LocalOk (b c : Nat) : Bool :=
  decide (asDist b ≤ asDist c + 1) &&
    (!(asDist c + 1 == asDist b) || shape b == tierOfAs network c :: shape c)

/-- `l` is a walk from AS `b` (exclusive) to `edge0_0`'s AS, by local steps. -/
def WalkFrom : Nat → List Nat → Prop
  | b, [] => b = asv o
  | b, c :: l => LocalOk b c = true ∧ WalkFrom c l

/-! ## Facts checked by computation -/

/-- The computed facts about the AS graph. -/
def graphCheck : Bool :=
  asDist (asv o) == 0 && shape (asv o) == [] &&
  (List.range network.size).all fun i => asIdx.get? (asv i) == some i

theorem graphCheck_ok : graphCheck = true := by native_decide

theorem asDist_origin : asDist (asv o) = 0 := by
  have h := graphCheck_ok
  simp only [graphCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem shape_origin : shape (asv o) = [] := by
  have h := graphCheck_ok
  simp only [graphCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem asIdx_asv {i : Nat} (hi : i < network.size) : asIdx.get? (asv i) = some i := by
  have h := graphCheck_ok
  simp only [graphCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact h.2 i hi

theorem asDist_asv {i : Nat} (hi : i < network.size) : asDist (asv i) = dist i := by
  unfold asDist
  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, asIdx_asv hi]
  rfl

theorem asv_inj {i j : Nat} (hi : i < network.size) (hj : j < network.size)
    (h : asv i = asv j) : i = j := by
  have h1 := asIdx_asv hi
  rw [h, asIdx_asv hj] at h1
  exact (Option.some.inj h1).symm

/-! ## Walks -/

theorem walk_dist : ∀ (b : Nat) (l : List Nat), WalkFrom b l → asDist b ≤ l.length
  | b, [], h => by simp only [WalkFrom] at h; rw [h, asDist_origin]; exact Nat.zero_le _
  | b, c :: l, h => by
    obtain ⟨h1, h2⟩ := h
    have := walk_dist c l h2
    simp only [LocalOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [List.length_cons]
    omega

/-- The ASes of a walk as long as the distance of its start are nearer. -/
theorem walk_short : ∀ (b : Nat) (l : List Nat), WalkFrom b l → l.length = asDist b →
    ∀ x ∈ l, asDist x < asDist b
  | b, [], _, _, x, hx => by simp at hx
  | b, c :: l, h, hl, x, hx => by
    obtain ⟨h1, h2⟩ := h
    have hc := walk_dist c l h2
    simp only [LocalOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [List.length_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := walk_short c l h2 (by omega) x hx
      omega

/-- The tiers of a walk as long as the distance of its start. -/
theorem walk_shape : ∀ (b : Nat) (l : List Nat), WalkFrom b l → l.length = asDist b →
    l.map (tierOfAs network) = shape b
  | b, [], h, _ => by simp only [WalkFrom] at h; rw [h, shape_origin]; rfl
  | b, c :: l, h, hl => by
    obtain ⟨h1, h2⟩ := h
    have hc := walk_dist c l h2
    simp only [LocalOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at h1
    simp only [List.length_cons] at hl
    have hcl : l.length = asDist c := by omega
    rcases h1.2 with h3 | h3
    · omega
    · rw [h3, List.map_cons, walk_shape c l h2 hcl]

/-- A walk that is not empty passes through `edge0_0`'s AS. -/
theorem walk_origin : ∀ (b : Nat) (l : List Nat), WalkFrom b l → l ≠ [] → asv o ∈ l
  | _, [], _, h => absurd rfl h
  | _, c :: [], h, _ => by
    simp only [WalkFrom] at h
    simp [h.2]
  | _, c :: d :: l, h, _ =>
    List.mem_cons_of_mem _ (walk_origin c (d :: l) h.2 (by simp))

end FatTree.Plain.K20.Sol
