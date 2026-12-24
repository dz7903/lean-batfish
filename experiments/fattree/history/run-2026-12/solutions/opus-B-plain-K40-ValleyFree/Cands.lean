import experiments.fattree.runs.trial.Defs
set_option linter.unusedSimpArgs false

/-!
# Where the candidates of a BGP RIB come from, with nothing announced from outside
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The redistribution policies of a BGP process, as `Router.bgpStep` lists them. -/
def policiesOf (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

/-- The candidates of the BGP RIB: redistributed routes, through one of the configured
policies, and routes learned from neighbors, when there are no announcements, aggregates or
input. -/
theorem cand_cases {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ policiesOf r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, pol, hnm, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
      rw [hann] at ha; simp at ha
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

/-- One step of `localBest`. -/
def lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) : localBest p rs = rs.foldl (lbStep p) #[] :=
  rfl

theorem lbStep_keep {p : BgpProcess} {acc : Array Route} {r : Route} {n : Prefix}
    (h : ∃ z ∈ acc, z.network = n) : ∃ z ∈ lbStep p acc r, z.network = n := by
  obtain ⟨z, hz, hzn⟩ := h
  unfold lbStep
  simp only []
  split
  · exact ⟨z, Array.mem_push_of_mem _ hz, hzn⟩
  · rename_i i hi
    split
    · obtain ⟨hilt, hip, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
      by_cases hji : j = i
      · subst hji
        refine ⟨r, ?_, ?_⟩
        · simp only [Array.set!, Array.setIfInBounds, hj, dite_true]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hip
          rw [← hzn, hip.1]
      · refine ⟨acc[j], ?_, hzn⟩
        rw [Array.mem_iff_getElem]
        refine ⟨j, by simp [Array.set!]; exact hj, ?_⟩
        simp only [Array.set!]
        exact Array.getElem_setIfInBounds_ne hj (Ne.symm hji)
    · exact ⟨z, hz, hzn⟩

theorem lbStep_self (p : BgpProcess) (acc : Array Route) (r : Route) :
    ∃ z ∈ lbStep p acc r, z.network = r.network := by
  by_cases hP : ∃ z ∈ acc, z.network = r.network
  · exact lbStep_keep hP
  · unfold lbStep
    simp only []
    split
    · exact ⟨r, by simp, rfl⟩
    · rename_i i hi
      obtain ⟨hilt, hip, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hip
      exact absurd ⟨acc[i], Array.getElem_mem hilt, hip.1⟩ hP

/-- `localBest` keeps a route for the network of each route it is given. -/
theorem localBest_exists {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  rw [localBest_eq, ← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  suffices ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) →
      ∃ z ∈ l.foldl (lbStep p) acc, z.network = y.network from this _ _ (Or.inl hy)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (lbStep_self p acc _)
      · exact Or.inl h
    · exact Or.inr (lbStep_keep h)

end FatTree.PlainProof
