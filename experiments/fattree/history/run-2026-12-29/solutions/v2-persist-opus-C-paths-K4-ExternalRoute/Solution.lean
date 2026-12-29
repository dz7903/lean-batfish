import experiments.fattree.runs.trial.Table

/-!
# Every edge router reaches an external prefix (4 pods)

The proof is a `ReachSpec` (`Spec.lean`): symbolic interfaces for every router, one per tier and class
of AS paths; the solver proves the condition of every link and import (`Table.lean`, `link_classes`),
and `ReachSpec.eventuallyStable` concludes through `PrefixProof`, the CB-graph of `CBGraph/Bgp`. What
is left here: the setting gives what the interfaces assume of announcements, and the interfaces give
the requirement.
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree.Paths.K4.Sol

namespace Sol

theorem net_eq : network = Network.ofSnapshot spec.snapshot := rfl

theorem net_ok : spec.netOk network = true := by native_decide

/-- The edge routers, by index. -/
def target (i : Nat) : Bool := 12 ≤ i

theorem reach_ok : spec.reachOk network 2 target = true := by native_decide

theorem base_in : network.baseIn fabricBlocks = true := by native_decide

theorem roots_core : ∀ i : Fin network.size, spec.roots i.val = true → tier (hostOf network i) = some 2 := by
  native_decide

theorem edge_target : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → target i.val = true := by
  native_decide

theorem blocks_eq : fabricBlocks = [blk1, blk2, blk3, blk4] := by native_decide

/-! ## Classes -/

def clsOf : Nat → Regex
  | 1 => cls1 | 2 => cls2 | 3 => cls3 | 4 => cls4 | 5 => cls5 | 6 => cls6 | 7 => cls7 | _ => cls8

theorem parses1 : parsesTo (classRegex 1) cls1 = true := by native_decide
theorem parses2 : parsesTo (classRegex 2) cls2 = true := by native_decide
theorem parses3 : parsesTo (classRegex 3) cls3 = true := by native_decide
theorem parses4 : parsesTo (classRegex 4) cls4 = true := by native_decide
theorem parses5 : parsesTo (classRegex 5) cls5 = true := by native_decide
theorem parses6 : parsesTo (classRegex 6) cls6 = true := by native_decide
theorem parses7 : parsesTo (classRegex 7) cls7 = true := by native_decide
theorem parses8 : parsesTo (classRegex 8) cls8 = true := by native_decide

theorem parses (u : Nat) (h1 : 1 ≤ u) (h8 : u ≤ 8) : parsesTo (classRegex u) (clsOf u) = true := by
  match u, h1, h8 with
  | 1, _, _ => exact parses1
  | 2, _, _ => exact parses2
  | 3, _, _ => exact parses3
  | 4, _, _ => exact parses4
  | 5, _, _ => exact parses5
  | 6, _, _ => exact parses6
  | 7, _, _ => exact parses7
  | 8, _, _ => exact parses8

theorem inClass_iff {u : Nat} (h1 : 1 ≤ u) (h8 : u ≤ 8) (r : Route) :
    InClass u r ↔ (clsOf u).find r.asPath.render = true := by
  unfold InClass
  rw [regexFind_of_parsesTo (parses u h1 h8)]
  simp [pure, Except.pure]

theorem only_iff {t : Nat} {s : String} :
    Only t s ↔ ∀ u, 1 ≤ u → u ≤ 8 → (clsOf u).find s = decide (t = u) := by
  unfold Only
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ u h1 h8
    match u, h1, h8 with
    | 1, _, _ => exact e1
    | 2, _, _ => exact e2
    | 3, _, _ => exact e3
    | 4, _, _ => exact e4
    | 5, _, _ => exact e5
    | 6, _, _ => exact e6
    | 7, _, _ => exact e7
    | 8, _, _ => exact e8
  · intro h
    exact ⟨h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 3 (by omega) (by omega),
      h 4 (by omega) (by omega), h 5 (by omega) (by omega), h 6 (by omega) (by omega),
      h 7 (by omega) (by omega), h 8 (by omega) (by omega)⟩

theorem ofClass_iff {t : Nat} {r : Route} : OfClass t r ↔ Only t r.asPath.render := by
  rw [only_iff]
  unfold OfClass
  refine forall_congr' fun u => forall_congr' fun h1 => forall_congr' fun h8 => ?_
  rw [inClass_iff h1 h8]
  constructor
  · intro h
    cases hf : (clsOf u).find r.asPath.render
    · have : ¬ u = t := fun e => by rw [h.mpr e] at hf; cases hf
      simp only [Bool.false_eq, decide_eq_false_iff_not]; omega
    · simp only [Bool.true_eq, decide_eq_true_eq]; exact (h.mp hf).symm
  · intro h
    rw [h]; simp only [decide_eq_true_eq]; omega

/-! ## The interfaces -/

theorem I_bgp : ∀ i r, spec.I i r → r.isBgpRoute = true ∧ r.nonRouting = false :=
  fun _ _ h => ⟨h.1.1, h.1.2.1⟩

theorem I_req : ∀ i r, spec.I i r →
    (FatTree.communitiesOf r).contains FatTree.externalTag = true ∧ Only i.2 r.asPath.render :=
  fun _ _ h => ⟨h.1.2.2.1, h.2.1⟩

/-! ## The setting -/

theorem announced_nh {p : Prefix} {t : Nat} :
    ∀ i x, Announced network p t i x → ∀ a ∈ x, a.2.nextHop = .ip a.1 := by
  intro i x hx a ha
  obtain ⟨n, as, cs, med, o, he⟩ := hx.1 a ha
  rw [he]; rfl

theorem announced_M {p : Prefix} (hp : External p) {t : Nat} :
    ∀ i x, Announced network p t i x → ∀ a ∈ x, a.2.network = p → spec.M t a.2 := by
  intro i x hx a ha hn
  obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hd, he, hne, hna⟩ := hx.2.1 a ha hn
  obtain ⟨n, as, cs, med, o, hann⟩ := hx.1 a ha
  have hb : ∀ q ∈ [blk1, blk2, blk3, blk4], q.containsPrefix a.2.network = false := by
    rw [← blocks_eq, hn]; exact hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  unfold FatTree.communitiesOf at hd he hne hna
  simp only [spec, M]
  refine ⟨by rw [hann]; rfl, by rw [hann]; rfl, ?_, ofClass_iff.mp hcls, hd, he, hne, hna, hb.1, hb.2.1,
    hb.2.2.1, hb.2.2.2,
    Nat.le_of_lt_succ a.2.network.len.isLt, a.2.network.len.isLt⟩
  rw [hpath]
  exact inRe_path (inRe_literal (by decide)) fun b hb => inRe_lessThan (hasns b hb).1 (hasns b hb).2

end Sol

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hc : t ∈ spec.cases := by
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false]; omega
  refine ReachSpec.eventuallyStable Sol.net_eq Sol.net_ok table_ok Sol.I_bgp hc
    (Network.base_ne Sol.base_in hp) Sol.announced_nh (Sol.announced_M hp) ?_ Sol.reach_ok _ ?_
  · intro i x hi hx
    exact hx.2.2 (Sol.roots_core i hi)
  · intro X hreach hP
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hn⟩ := hreach i (Sol.edge_target i hi)
      exact ⟨r, hr, hn⟩
    · have := Sol.I_req _ r (hP i r hr.1 hr.2).1
      exact ⟨this.1, Sol.ofClass_iff.mpr this.2⟩

end FatTree.Paths.K4
