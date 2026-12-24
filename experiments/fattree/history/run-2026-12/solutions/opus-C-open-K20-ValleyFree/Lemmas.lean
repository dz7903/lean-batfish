import experiments.fattree.runs.trial.Defs

/-!
# Lemmas about one router's update

What the library's lemmas leave to the proof: a router exports a best path that it originated
(Cisco exports BGP-RIB routes received from itself even when inactive), the local origination
keeps a route for each prefix, a configured route of distance 0 is in the main RIB, and the
redistribution into BGP, read through the residual of its policy for the destination.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Reasoning

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB or that it originated, when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · rcases hkeep with hact | ⟨hexp, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem fold_keeps {f : Array Route → Route → Array Route} {x : Route}
    (hstep : ∀ acc a y, y ∈ acc → ∃ y' ∈ f acc a, y'.network = y.network)
    (hself : ∀ acc a, ∃ y' ∈ f acc a, y'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network
  | [], _, h => by
    rcases h with h | h
    · cases h
    · exact h
  | a :: as, acc, h => by
    apply fold_keeps hstep hself as (f acc a)
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hself acc x)
      · exact Or.inl h
    · obtain ⟨y', hy', hyy⟩ := hstep acc a y hy
      exact Or.inr ⟨y', hy', hyy.trans hyx⟩

/-- Local origination keeps a route for each prefix it is offered a route for. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_keeps ?_ ?_ rs.toList #[] (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc a y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hc, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      split
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : j = i
        · subst hji
          refine ⟨a, ?_, hc.1.symm⟩
          rw [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hlt
        · refine ⟨acc[j], ?_, rfl⟩
          rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds] <;> simp [Ne.symm hji, hj]⟩
      · exact ⟨y, hy, rfl⟩
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hc, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      split
      · refine ⟨a, ?_, rfl⟩
        rw [Array.set!_eq_setIfInBounds]
        exact Array.mem_setIfInBounds hlt
      · exact ⟨acc[i], Array.getElem_mem hlt, hc.1⟩
/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {y : Route} (hy : y ∈ rs)
    (hnr : y.nonRouting = false) (hz : y.admin = 0 ∧ y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro z _
  right
  simp [Rib.morePreferred, Rib.mainPreference, hz.1, hz.2]

/-! ## Redistribution into BGP, by the residual of the policy -/

/-- The context in which a router's redistribution policy runs on a route for `dst`. -/
def ciOf (c : Configuration) : CtxInfo :=
  { config := c, useOutputAttributes := Policy.useOutputAttributesFor c, outputKind := .bgp
    net := some FatTree.dst }

/-- The redistribution policy rejects every route for `dst`. -/
def redistRejects (c : Configuration) (pol : RoutingPolicy) : Bool :=
  (resolvePolicy (ciOf c) pol).rejects

/-- The residual of `edge0_0`'s redistribution policy for `dst`. -/
def treeO : Tree Bool :=
  .act (.setWeight 32768)
    (.ite (.protocolIn #[.aggregate, .bgp, .ibgp]) (.ret false)
      (.act (.setOrigin .igp) (.ret true)))

/-- What the redistribution of a route for `dst` gives, from the residual of the policy. -/
theorem redistribute_holds {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x : Route} (hx : x.network = FatTree.dst) (hb : x.isBgpRoute = false)
    {Qacc : Route → Prop} {Qrej : Prop} {E : String → Prop}
    (h : (resolvePolicy (ciOf c) pol).vcAcc x
      { Bgp.fromMainRib x p.routerId x.nextHopIp? p.ebgpAdminCost .bgp mech with nonRouting := true }
      Qacc Qrej E) :
    Staged.Holds (Bgp.redistribute c p pol mech x)
      (fun o => match o with | some y => Qacc y | none => Qrej) E := by
  have hh := process_vc (ci := ciOf c) (by intro q hq; cases hq; exact hx) h
  have he : Bgp.redistribute c p pol mech x =
      (Policy.process ((ciOf c).ctx x) pol
        { Bgp.fromMainRib x p.routerId x.nextHopIp? p.ebgpAdminCost .bgp mech with
          nonRouting := true } >>= fun o => pure (if o.accepted then some o.output else none)) := by
    unfold Bgp.redistribute
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [he]
  revert hh
  cases Policy.process ((ciOf c).ctx x) pol _ with
  | error m => intro hh; exact hh
  | ok o =>
    intro hh
    simp only [Staged.Holds] at hh
    show (match (if o.accepted = true then some o.output else none) with
      | some y => Qacc y | none => Qrej)
    split at hh <;> simp_all
theorem redistribute_none {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (hrej : redistRejects c pol = true)
    (hx : x.network = FatTree.dst) (hy : Bgp.redistribute c p pol mech x = .ok (some y)) : False := by
  by_cases hb : x.isBgpRoute = true
  · rw [redistribute_bgpRoute hb] at hy; cases hy
  · have := redistribute_holds (pol := pol) (p := p) (mech := mech) (c := c) hx
      (by simpa using hb) (Qacc := fun _ => False) (Qrej := True) (E := fun _ => True)
      (Tree.vcAcc_of_rejects hrej _ _ _ trivial fun _ => trivial)
    rw [hy] at this
    exact this

end FatTree.Open.K20.Proof
