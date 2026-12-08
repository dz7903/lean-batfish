import LeanBatfishLib

/-!
# Lemmas for the reference proofs of group C

Copied from the reference proofs of the fat-tree experiment
(`experiments/fattree/reference/Reach/Lemmas.lean`). Facts about one router's update that the
library does not have yet: a router sends a best path
it keeps for export (active, or its own from its BGP RIB); local origination keeps a route of
each prefix; a route a router redistributes from its old main RIB is a candidate of its BGP RIB;
and a route of least preference key is in a table built by `bestBy`.
-/

namespace FatTree.ReferenceC

open LeanBatfish LeanBatfish.Model

/-- A router sends, over a session without add-path, the export of each best path it keeps for
export: one active in its main RIB, or its own when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (r.bgp.map (·.receivedFrom) = some .self ∧ k.config.exportBgpFromBgpRib = true))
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
    · rcases hkeep with hact | ⟨hself, hexp⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hself, hexp, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A fold whose every step keeps a route of each network it had, and adds one of the
network of the element it takes, ends with a route of each network it had or took. -/
theorem foldl_networks {α : Type} (f : Array Route → α → Array Route) (net : α → Prefix)
    (hstep : ∀ acc a, (∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network) ∧
      ∃ y ∈ f acc a, y.network = net a) :
    ∀ (l : List α) (acc : Array Route) (p : Prefix),
      ((∃ a ∈ l, net a = p) ∨ ∃ y ∈ acc, y.network = p) → ∃ y ∈ l.foldl f acc, y.network = p
  | [], _, _, h => by simpa using h
  | a :: l, acc, p, h => by
    rw [List.foldl_cons]
    refine foldl_networks f net hstep l _ p ?_
    rcases h with ⟨b, hb, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr ((hstep acc b).2)
      · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ((hstep acc a).1 y hy)

/-- Replacing the route at a position by one of the same network keeps a route of each
network. -/
theorem set_networks {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hr : r.network = acc[i].network) :
    ∀ z ∈ acc, ∃ y ∈ acc.set! i r, y.network = z.network := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
  by_cases hji : j = i
  · subst hji
    refine ⟨r, ?_, hr⟩
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.mem_setIfInBounds hj
  · refine ⟨acc[j], ?_, rfl⟩
    simp only [Array.set!_eq_setIfInBounds]
    have : (acc.setIfInBounds i r)[j]'(by simpa using hj) = acc[j] :=
      Array.getElem_setIfInBounds_ne hj (Ne.symm hji)
    rw [← this]
    exact Array.getElem_mem _

/-- Local origination keeps a route of each prefix it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_networks _ Route.network (fun acc r => ?_) rs.toList #[] x.network
    (Or.inl ⟨x, Array.mem_toList_iff.mpr hx, rfl⟩)
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      exact hpi.1
    split
    · refine ⟨set_networks hlt hnet.symm, r, ?_, rfl⟩
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.mem_setIfInBounds hlt
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, acc[i], Array.getElem_mem _, hnet⟩

/-- A route a router redistributes from its old main RIB gives a candidate of its BGP RIB with
the same network. -/
theorem bgpCandidates_origin {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hm
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hzz : z ∈ zs := collect_mem hzs' (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hm' hzs hzz
  obtain ⟨w, hw, hwn⟩ := localBest_network (p := p) hzo
  obtain ⟨y, hy, hyw⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hw) :
      w ∈ localBest p originated ++ _ ++ _)
  exact ⟨y, hy, (congrArg Prod.fst hyw).trans hwn⟩

/-- A route whose preference key is least among those of its network is in a table built by
`bestBy`. -/
theorem mem_bestBy_of_least {key : Route → Nat × Nat} {rs : Array Route} {r : Route}
    (hr : r ∈ rs) (hleast : ∀ y ∈ rs, y.network = r.network → Rib.morePreferred (key y) (key r) = false) :
    r ∈ LeanBatfish.bestBy key rs := by
  unfold LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨hr, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  by_cases hyn : y.network = r.network
  · exact Or.inr (hleast y hy hyn)
  · exact Or.inl hyn

/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {r : Route} (hr : r ∈ rs)
    (hnr : r.nonRouting = false) (ha : r.admin = 0) (hm : r.metric = 0) : r ∈ mainRib rs := by
  unfold mainRib
  refine mem_bestBy_of_least (Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩) fun y _ _ => ?_
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- An address resolves in a main RIB without routes marked `nonForwarding` once the RIB is
offered a routing route for a prefix that contains the address. -/
theorem resolves_of_offered {rs : Array Route} {y0 : Route} (h0 : y0 ∈ rs)
    (hnr : y0.nonRouting = false) {ip : Ip} {len : Nat} (hl : len < 33)
    (hn : y0.network = Prefix.make ip ⟨len, hl⟩) (hf : Every Fwd (mainRib rs)) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨y0, h0, hn, hnr⟩
  exact resolvable_mainRib hy (hf y hy) hl hyn

end FatTree.ReferenceC
