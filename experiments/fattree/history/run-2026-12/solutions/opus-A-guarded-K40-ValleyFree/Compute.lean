import experiments.fattree.runs.trial.Proof

/-! The routes for the destination each router may hold, computed as a closure. -/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model

def addR (acc : Array Route) (y : Route) : Array Route :=
  if blk y.network && !acc.contains y then acc.push y else acc

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => addR acc y
  | _ => acc

/-- What router `i` gets from the routes `D` newly found (by router), added to `acc`. -/
def roundAt (N : Network) (D : Array (Array Route)) (acc : Array Route) (i : Nat) :
    Array Route := Id.run do
  let some r := N.routers[i]? | return acc
  let mut acc := acc
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in D.getD i #[] do
          if blk x.network then acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    let some k := N.routers[l.sender]? | continue
    let s := l.session.reverse
    for x in D.getD l.sender #[] do
      if !blk x.network then continue
      match Bgp.exportRoute k.config s x with
      | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
      | _ => pure ()
      if !x.isBgpRoute then
        match Bgp.exportMainRibRoute k.config s x (fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?) with
        | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
        | _ => pure ()
  return acc

/-- Worklist closure: `T` the routes found, `D` the ones found last. -/
def closure (N : Network) : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, T, _ => T
  | f + 1, T, D =>
    let T' := (Array.range N.size).map fun i => roundAt N D (T.getD i #[]) i
    let D' := (Array.range N.size).map fun i =>
      let old := T.getD i #[]
      (T'.getD i #[]).filter (!old.contains ·)
    if D'.all (·.isEmpty) then T' else closure N f T' D'

def T0 (N : Network) : Array (Array Route) :=
  N.routers.map fun r => r.base.foldl addR #[]

def closed (N : Network) : Array (Array Route) := closure N 30 (T0 N) (T0 N)

def rootOf (N : Network) : Nat := (N.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

/-- All the checks. -/
def allOkB (N : Network) (Ut : Array (Array Route)) (tab : Array (Option (Nat × Nat))) : Bool :=
  let U := fun i => Ut.getD i #[]
  N.stepCheck && indexOkB N && blockOkB N U && actAllB N U &&
  liveOkB N U (rootOf N) tab && tableOkB N (tierTable N) && vfOkB N U (tierTable N)

end FatTree.Sol

namespace FatTree.Sol
open LeanBatfish LeanBatfish.Model

theorem of_allOk {N : Network} {Ut : Array (Array Route)} {tab : Array (Option (Nat × Nat))}
    (h : allOkB N Ut tab = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  simp only [allOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact main_thm h1 h2 h3 h4 h5 h6 h7

end FatTree.Sol

namespace FatTree.Sol
open LeanBatfish LeanBatfish.Model

/-- Heuristic for the closure only: edge routers other than the origin send nothing for the
destination. (The checks evaluate every route anyway.) -/
def skipSender (N : Network) (k : Nat) : Bool :=
  match N.routers[k]? with
  | some r => r.config.hostname.startsWith "edge" && r.config.hostname != "edge0_0"
  | none => true

def addH (acc : Array Route × Std.HashSet Route) (y : Route) : Array Route × Std.HashSet Route :=
  if blk y.network && !acc.2.contains y then (acc.1.push y, acc.2.insert y) else acc

def addOptH (acc : Array Route × Std.HashSet Route) : EvalM (Option Route) → Array Route × Std.HashSet Route
  | .ok (some y) => addH acc y
  | _ => acc

def roundAtH (N : Network) (D : Array (Array Route)) (acc : Array Route × Std.HashSet Route) (i : Nat) :
    Array Route × Std.HashSet Route := Id.run do
  let some r := N.routers[i]? | return acc
  let mut acc := acc
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in D.getD i #[] do
          if blk x.network then acc := addOptH acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if skipSender N l.sender then continue
    let some k := N.routers[l.sender]? | continue
    let s := l.session.reverse
    for x in D.getD l.sender #[] do
      if !blk x.network then continue
      match Bgp.exportRoute k.config s x with
      | .ok (some y) => acc := addOptH acc (Bgp.importRoute r.config l.session y)
      | _ => pure ()
      if !x.isBgpRoute then
        match Bgp.exportMainRibRoute k.config s x (fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?) with
        | .ok (some y) => acc := addOptH acc (Bgp.importRoute r.config l.session y)
        | _ => pure ()
  return acc

def closureH (N : Network) : Nat → Array (Array Route × Std.HashSet Route) → Array (Array Route) →
    Array (Array Route)
  | 0, T, _ => T.map (·.1)
  | f + 1, T, D =>
    let T' := (Array.range N.size).map fun i => roundAtH N D (T.getD i (#[], {})) i
    let D' := (Array.range N.size).map fun i =>
      let n := (T.getD i (#[], {})).1.size
      (T'.getD i (#[], {})).1.extract n
    if D'.all (·.isEmpty) then T'.map (·.1) else closureH N f T' D'

def closedH (N : Network) : Array (Array Route) :=
  let T0 := N.routers.map fun r => r.base.foldl addH (#[], {})
  closureH N 30 T0 (T0.map (·.1))

end FatTree.Sol

namespace FatTree.Sol
open LeanBatfish LeanBatfish.Model

/-- The block check on routers `a, ..., a + n - 1`. -/
def sliceOkB (N : Network) (U : Nat → Array Route) (a n : Nat) : Bool :=
  (List.range' a n).all fun i => match N.routers[i]? with
    | some r => N.blockRouterCheck blk U (fun _ _ => #[]) r
    | none => true

theorem blockOk_of_slices {N : Network} {U : Nat → Array Route} {m c : Nat}
    (hsize : N.size ≤ m * c) (h : ∀ k < m, sliceOkB N U (c * k) c = true) : blockOkB N U = true := by
  unfold blockOkB
  apply Array.all_eq_true'.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  have hsz : N.size = N.routers.size := rfl
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; rw [Nat.mul_zero] at hsize; omega
    · exact h0
  have hk : i / c < m := by
    rw [Nat.div_lt_iff_lt_mul hc]; omega
  have hs := h (i / c) hk
  unfold sliceOkB at hs
  have hmem : i ∈ List.range' (c * (i / c)) c := by
    rw [List.mem_range']
    refine ⟨i - c * (i / c), ?_, ?_⟩
    · have := Nat.mod_lt i hc
      have := Nat.div_add_mod i c
      omega
    · have := Nat.div_add_mod i c
      simp; omega
  have := List.all_eq_true.mp hs i hmem
  rw [getElem?_pos N.routers i hi] at this
  exact this

/-- The checks other than the block check. -/
def restOkB (N : Network) (Ut : Array (Array Route)) (tab : Array (Option (Nat × Nat))) (size : Nat) :
    Bool :=
  let U := fun i => Ut.getD i #[]
  N.size == size && N.stepCheck && indexOkB N && actAllB N U &&
  liveOkB N U (rootOf N) tab && tableOkB N (tierTable N) && vfOkB N U (tierTable N)

theorem of_checks {N : Network} {Ut : Array (Array Route)} {tab : Array (Option (Nat × Nat))}
    {m c : Nat} (h : restOkB N Ut tab (m * c) = true)
    (hb : ∀ k < m, sliceOkB N (fun i => Ut.getD i #[]) (c * k) c = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  simp only [restOkB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact main_thm h1 h2 (blockOk_of_slices (Nat.le_of_eq h0) hb) h4 h5 h6 h7

end FatTree.Sol
