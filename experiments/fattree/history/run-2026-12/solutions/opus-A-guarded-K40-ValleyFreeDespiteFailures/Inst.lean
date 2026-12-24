import experiments.fattree.runs.trial.Main

/-!
# The checks of the fat tree with 40 pods, computed

The chains from `edge0_0` to each edge router (`pathsOf`), and all the checks (`checkAll`).
-/

namespace FatTree.Trial.K40

open LeanBatfish LeanBatfish.Model

/-- The router at index `k`. -/
def toFin (net : Network) (k : Nat) : Option (Fin net.size) :=
  if h : k < net.size then some ⟨k, h⟩ else none

/-- The index of each hostname. -/
def nameMap (net : Network) : Std.HashMap String Nat :=
  net.routers.foldl (init := {}) fun m r => m.insert r.config.hostname r.index

def look (net : Network) (m : Std.HashMap String Nat) (name : String) : Option (Fin net.size) :=
  (m.get? name).bind (toFin net)

/-- Pod and index of an edge router, from its hostname `edge<p>_<x>`. -/
def parseEdge (host : String) : Option (Nat × Nat) :=
  match ((host.drop 4).toString.splitOn "_") with
  | [p, x] => do pure ((← p.toNat?), (← x.toNat?))
  | _ => none

/-- The 20 chains from `edge0_0` to edge router `e`: through `aggr0_i`, and, outside pod 0,
`core<20 i>` and `aggr<p>_i`. -/
def pathsOf (net : Network) (m : Std.HashMap String Nat) (e : Fin net.size) :
    List (List (Fin net.size)) :=
  match parseEdge (hostOf net e) with
  | some (p, _) =>
    (List.range 20).filterMap fun i => do
      let a0 ← look net m s!"aggr0_{i}"
      if p == 0 then pure [a0, e]
      else
        let c ← look net m s!"core{20 * i}"
        let ap ← look net m s!"aggr{p}_{i}"
        pure [a0, c, ap, e]
  | none => []

def pathsOkB (net : Network) (U : Nat → Array Route) (m : Std.HashMap String Nat)
    (e00 e : Fin net.size) : Bool :=
  let Ps := pathsOf net m e
  20 ≤ Ps.length && decide ((Ps.map (links net e00)).Pairwise Disjoint) &&
    Ps.all fun P => chainB net U e00 P && P.getLastD e00 == e

def checkAll (net : Network) (U : Nat → Array Route) (e00 : Fin net.size) : Bool :=
  let m := nameMap net
  let asl := asList net
  net.stepCheck &&
  (List.finRange net.size).all (fun i => net.blockRouterCheck blk U menu (rt net i)) &&
  (List.finRange net.size).all (fun i => fwdRouterB (rt net i)) &&
  (List.finRange net.size).all (fun i => (rt net i).index == i.val) &&
  (List.finRange net.size).all (fun i => (rt net i).bgpLinks.all (·.sender != i.val)) &&
  originB (rt net e00) (U e00) &&
  asl.all (fun a => tierOfAs net a == tierNum a) &&
  (List.finRange net.size).all (fun i =>
    (U i).all fun r => !blk r.network || valleyB net asl (hostOf net i) r) &&
  (List.finRange net.size).all (fun e =>
    !(tier (hostOf net e) == some 0) || e == e00 || pathsOkB net U m e00 e)


theorem all_finRange {n : Nat} {p : Fin n → Bool} (h : (List.finRange n).all p = true) (i : Fin n) :
    p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem facts_of_check {net : Network} {U : Nat → Array Route} {e00 : Fin net.size}
    (h : checkAll net U e00 = true) : Facts net U e00 := by
  unfold checkAll at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstep, hblock⟩, hfwd⟩, hidx⟩, hself⟩, horig⟩, htiers⟩, hvalley⟩, hpaths⟩ := h
  refine ⟨hstep, all_finRange hblock, all_finRange hfwd, fun i => ?_, fun i l hl => ?_, horig,
    fun i r hr hrb => ?_, fun e he => ?_⟩
  · simpa using all_finRange hidx i
  · have := all_finRange hself i
    simp only [Array.all_eq_true', bne_iff_ne, ne_eq] at this
    exact this l hl
  · have := all_finRange hvalley i
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this r hr with h | h
    · rw [hrb] at h; cases h
    · exact valleyB_sound net htiers h
  · have := all_finRange hpaths e
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    rcases this with (h | h) | h
    · exact absurd he (by simpa [IsEdge] using h)
    · exact Or.inl h
    · right
      unfold pathsOkB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hlen, hdisj⟩, hall⟩ := h
      exact ⟨_, hlen, hdisj, hall⟩


/-- All the checks, with `edge0_0` as the origin. -/
def checkTop (net : Network) (U : Nat → Array Route) : Bool :=
  match look net (nameMap net) "edge0_0" with
  | some e00 => checkAll net U e00
  | none => false

theorem facts_of_top {net : Network} {U : Nat → Array Route} (h : checkTop net U = true) :
    ∃ e00, Facts net U e00 := by
  unfold checkTop at h
  split at h
  · exact ⟨_, facts_of_check h⟩
  · cases h

end FatTree.Trial.K40
