import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Facts about one update used by the proof

* `upThenDown_of_B`: the check of valley-free tier lists is sound;
* `localBest_network`: originating keeps a route for every network it is given;
* `bgpCandidates_originated`: a route the router originates gives a candidate for its network;
* `exports_mem_adv`: on a session that advertises inactive routes, a router sends the export
  of each of its best paths.
-/

namespace FatTree.Open.K20.VF

open LeanBatfish LeanBatfish.Model Reasoning Policy

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of_B {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem mem_set!_network {acc : Array Route} {i : Nat} {r : Route}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, (hi hj).symm⟩
    show r ∈ acc.setIfInBounds i r
    exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hj, by simp⟩
  · refine ⟨acc[j], ?_, rfl⟩
    show acc[j] ∈ acc.setIfInBounds i r
    refine Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
    exact Array.getElem_setIfInBounds_ne hj hij

theorem localBest_network (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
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
  -- Each step keeps a route of each network already there, and one of the new route's.
  have hstep : ∀ acc r, (∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network) ∧
      ∃ y' ∈ f acc r, y'.network = r.network := by
    intro acc r
    subst hf
    simp only []
    split
    · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, r, Array.mem_push_self .., rfl⟩
    · rename_i i hfi
      have hnet : ∀ h : i < acc.size, acc[i].network = r.network := by
        intro h
        have := Array.findIdx?_eq_some_iff_getElem.mp hfi
        obtain ⟨h', hp, _⟩ := this
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1
      have hlt : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp hfi).1
      split
      · exact ⟨fun y hy => mem_set!_network hnet hy,
          mem_set!_network hnet (Array.getElem_mem hlt) |>.imp fun y' h => ⟨h.1, h.2.trans (hnet hlt)⟩⟩
      · exact ⟨fun y hy => ⟨y, hy, rfl⟩, acc[i], Array.getElem_mem hlt, hnet hlt⟩
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) → ∃ y ∈ l.foldl f acc, y.network = x.network from
    this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (hstep acc x).2)
      · exact ih _ (Or.inl h)
    · obtain ⟨y', hy', hn⟩ := (hstep acc a).1 y hy
      exact ih _ (Or.inr ⟨y', hy', hn.trans hyn⟩)

/-- A route the router originates, by redistributing a route of its main RIB through one of
its origination policies, gives a candidate for its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_network p originated hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (x := w)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, hwn]

/-- On a session that advertises inactive routes, without add-path, a router sends the export
of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Open.K20.VF
