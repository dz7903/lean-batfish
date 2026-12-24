import experiments.fattree.runs.trial.Defs

/-! General facts used by the proof. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- `exports_mem`, also for the routes a router originates itself. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rcases hact with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Two best paths of a BGP RIB for the same prefix are the same route. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have : p = q := by rw [← hxp, ← hyq, hn]
  subst this
  rw [hp] at hq
  exact Option.some.inj hq

theorem set!_network {acc : Array Route} {j : Nat} (hj : j < acc.size) {a : Route}
    (ha : acc[j].network = a.network) {n : Prefix} (h : ∃ y ∈ acc, y.network = n) :
    ∃ y ∈ acc.set! j a, y.network = n := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
  rw [Array.set!_eq_setIfInBounds]
  unfold Array.setIfInBounds
  simp only [hj, ↓reduceDIte]
  by_cases hkj : j = k
  · subst hkj
    exact ⟨a, Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩, ha.symm⟩
  · refine ⟨acc[k], Array.mem_iff_getElem.mpr ⟨k, by simpa using hk, ?_⟩, rfl⟩
    rw [Array.getElem_set]; simp [hkj]

theorem set!_self {acc : Array Route} {j : Nat} (hj : j < acc.size) {a : Route} :
    a ∈ acc.set! j a := by
  rw [Array.set!_eq_setIfInBounds]
  unfold Array.setIfInBounds
  simp only [hj, ↓reduceDIte]
  exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩

/-- `localBest` keeps a route for each network it is given one for. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize hf : (fun (acc : Array Route) (r : Route) =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) = f
  have hstep : ∀ acc a, (∃ y ∈ f acc a, y.network = a.network) ∧
      ∀ n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc a, y.network = n := by
    intro acc a
    subst hf
    dsimp only
    split
    · refine ⟨⟨a, Array.mem_push_self, rfl⟩, fun n ⟨y, hy, hyn⟩ => ⟨y, Array.mem_push_of_mem _ hy, hyn⟩⟩
    · rename_i j hj
      obtain ⟨hjl, hjp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hjp
      have hget : acc[j]! = acc[j] := by simp [hjl]
      split
      · exact ⟨⟨a, set!_self hjl, rfl⟩, fun n h => set!_network hjl hjp.1 h⟩
      · exact ⟨⟨acc[j], Array.getElem_mem _, hjp.1⟩, fun n h => h⟩
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep acc x).1
      · exact Or.inl h
    · exact Or.inr ((hstep acc a).2 _ h)

/-- A list of tiers that some split point cuts into a climb and a descent. -/
def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun j =>
    decide ((l.take j).Pairwise (· ≤ ·)) && decide ((l.drop j).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upDownB l = true) : UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, _, h1, h2⟩ := h
  exact ⟨l.take j, l.drop j, (List.take_append_drop j l).symm, h1, h2⟩

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match pathTiers network i r with
  | some l => upDownB l
  | none => false

theorem valleyFree_of {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, upThenDown_of h⟩
  · cases h

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol
open LeanBatfish LeanBatfish.Model
def chkVF : Bool :=
  (List.finRange network.size).all fun i => tier (hostOf network i) != some 0 || (S i.val).all (vfB i)
end FatTree.Plain.K4.Sol
