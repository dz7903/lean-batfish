import LeanBatfishLib

/-!
# Blocks with routes from outside rejected

`LeanBatfish.Model.step_block` bounds what peers outside the network announce in the block by
finite menus. Under the policy `open` they may announce anything; what keeps the block is that
the router imports none of it. These are the library's `bgpCandidates_block`, `bgpStep_block`
and `step_block` with that condition (`ExtRejects`) in place of the menus.
-/

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

set_option linter.deprecated.syntax false

/-- The router imports nothing in the block from its input. -/
def ExtRejects (block : Prefix → Bool) (r : Router) (input : Input) : Prop :=
  ∀ a ∈ input, ∀ e, r.externalPeers.find? (·.1 == a.1) = some e → ∀ y,
    Bgp.importRoute r.config e.2 a.2 = .ok (some y) → ¬ InBlock block y

theorem bgpCandidates_block' {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {p : BgpProcess} (hp : r.bgp = some p) {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    (hc : bgpBlockB N block U menu r = true) (hold : KeepsBlock block (U r.index) old)
    (hinput : ExtRejects block r input)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    Every (Fits block (U r.index)) cands := by
  have hold' := Every.ofKeeps hold
  simp only [bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hc
  obtain ⟨⟨⟨hann, hbgp⟩, hext⟩, hlk⟩ := hc
  unfold Router.bgpCandidates at h
  rw [hp] at hbgp
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hbgp
  obtain ⟨hagg, horigc⟩ := hbgp
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have horig' : Every (Fits block (U r.index)) originated := by
    intro y hy
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hy
    have hc := List.all_eq_true.mp horigc (name, mech) (by simpa [bgpOrigination] using hnm)
    simp only [] at hzs hc
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      rw [hpol] at hc
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact fits_transform (fun _ _ h => redistribute_network h) hc
        (hold'.1 x (Array.mem_toList_iff.mp hx)) (mem_ret_toArray hws hy)
  have hannd' : Every (Fits block (U r.index)) announced := by
    intro y hy
    obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
    refine fits_of_outside ?_
    show ¬ block y.network = true
    rw [announcementRoute_network (mem_ret_toArray hzs hy)]
    exact outside_of_outsideB (hann a (Array.mem_toList_iff.mp ha))
  have hrecv' : Every (Fits block (U r.index)) received := by
    intro y hy
    obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
    have hl := Array.mem_toList_iff.mp hl
    split at hzs
    · rename_i k hk
      have hc := hlk l hl
      rw [hk] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hc
      obtain ⟨⟨hadd, hgen⟩, hU⟩ := hc
      obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact received_fits hxs (hlinks l hl) hadd hgen hU (Array.mem_toList_iff.mp hx)
        (mem_ret_toArray hws hy)
    · simp [throw, throwThe, MonadExceptOf.throw] at hzs
  have hextl' : Every (Fits block (U r.index)) external := by
    intro y hy
    obtain ⟨⟨ip, x⟩, he, zs, hzs, hy⟩ := mem_collect hextl hy
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i ip' s he'
      intro hyin
      exact absurd hyin (hinput (ip, x) (Array.mem_toList_iff.mp he) (ip', s) he' y
        (mem_ret_toArray hzs hy))
  have haggs' : Every (Fits block (U r.index)) aggs := by
    intro y hy
    obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network haggs y hy
    refine fits_of_outside ?_
    show ¬ block y.network = true
    rw [hnet]; exact outside_of_outsideB (hagg a ha)
  have hcands : Every (Fits block (U r.index)) (evictSameSource (localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)) := by
    intro y hy
    have hy := mem_evictSameSource hy
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact horig' y (mem_localBest hy)
    · have hy := (Array.mem_filter.mp hy).1
      simp only [Array.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact hannd' y hy
      · exact hrecv' y hy
      · exact hextl' y hy
    · exact haggs' y hy
  exact hcands

theorem bgpStep_block' {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {res : Array Route × Array Route}
    (h : r.bgpStep N.routers X old oldMain input = .ok res)
    (hc : bgpBlockB N block U menu r = true) (hold : KeepsBlock block (U r.index) old)
    (hinput : ExtRejects block r input)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    Every (Fits block (U r.index)) res.1 ∧ Every (Fits block (U r.index)) res.2 := by
  cases hp : r.bgp with
  | none =>
    unfold Router.bgpStep at h
    simp [hp, pure, Except.pure] at h; subst h; simp
  | some p =>
    obtain ⟨cands, hc', rfl⟩ := Router.bgpStep_cands hp h
    have hcands := bgpCandidates_block' hp hc' hc hold hinput hlinks
    exact ⟨fun y hy => hcands y (mem_selectBgp (Or.inl hy)),
      fun y hy => hcands y (mem_selectBgp (Or.inr hy))⟩


theorem step_block' {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step N.routers X input = .ok st) (hc : N.blockRouterCheck block U menu r = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hinput : ExtRejects block r input)
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hbgp : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    KeepsBlock block (U r.index) st := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbase, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospfc⟩, hisisc⟩, hbgpc⟩ := hc
  unfold Router.step at h
  obtain ⟨⟨oi, oe, e1, e2, om⟩, hospfStep, h⟩ := bind_ok h
  have ho := ospfStep_block hospfStep (every_outside_of_all hol) hospfc hold
    (fun l hl => ⟨_, hospf l hl⟩)
  simp only [] at h
  obtain ⟨⟨i1, i2, im⟩, hisisStep, h⟩ := bind_ok h
  have hi := isisStep_block hisisStep (every_outside_of_all hi1) (every_outside_of_all hi2)
    hisisc hold (fun l hl => ⟨_, hisis l hl⟩)
  simp only [] at h
  obtain ⟨⟨kept, best⟩, hbgpStep, h⟩ := bind_ok h
  have hb := bgpStep_block' hbgpStep hbgpc hold hinput hbgp
  simp only [] at h
  obtain ⟨stat, hstat', h⟩ := bind_ok h
  obtain ⟨gens, hgens, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- Static routes and generated routes are outside the block.
  have hstat'' : Every (fun y => ¬ InBlock block y) stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat' hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact every_outside_of_all hstat y (Array.mem_toList_iff.mp hx)
  have hgens' : Every (fun y => ¬ InBlock block y) gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      show ¬ block y.network = true
      rw [activate_network (mem_ret_toArray hzs hy)]
      simp only [Array.all_eq_true'] at hgen
      exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hgm))
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  obtain ⟨h6, h7⟩ := hb
  obtain ⟨h8, h9, h10⟩ := hi
  have hbase' : Every (Fits block (U r.index)) r.base := by
    intro y hy
    simp only [Array.all_eq_true'] at hbase
    exact fits_of_fitsB (hbase y hy)
  have hexp : Every (Fits block (U r.index)) (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) kept best
      | none => #[]) := by
    split
    · exact Every.exposed h6 h7
    · simp
  refine ⟨?_, ?_⟩
  · simp only [Every.append]
    refine ⟨⟨Every.mainRib ?_, h6⟩, h7⟩
    simp only [Every.append]
    exact ⟨⟨⟨⟨⟨hbase', hstat''.fits⟩, hgens'.fits⟩, h5.fits⟩, h10.fits⟩, Every.filter hexp⟩
  · show Every _ (_ ++ _ ++ _ ++ _ ++ _ ++ _)
    every



/-- A router sends, over a session without add-path, the export of each best path active in
its main RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true)
    {e : Route}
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
    · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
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
  have keep : ∀ acc r (n : Prefix), (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc r, y.network = n := by
    intro acc r n ⟨y, hy, hyn⟩
    subst hf
    simp only []
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · rename_i i hi
      split
      · obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        simp only [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, ?_⟩
          · exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            rw [← hyn, hpi.1]
        · exact ⟨_, Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩, by
            rw [Array.getElem_setIfInBounds_ne hj hij]; exact hyn⟩
      · exact ⟨y, hy, hyn⟩
  have adds : ∀ acc r, ∃ y ∈ f acc r, y.network = r.network := by
    intro acc r
    subst hf
    simp only []
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · simp only [Array.set!_eq_setIfInBounds]
        exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, rfl⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        exact ⟨_, Array.getElem_mem hlt, hpi.1⟩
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
      · exact Or.inr (adds acc x)
      · exact Or.inl h
    · exact Or.inr (keep acc a _ h)

/-- A route the router redistributes from its main RIB gives a candidate for its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyz : y ∈ zs := collect_mem hzs' (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hnm' hzs hyz
  obtain ⟨c, hc, hcn⟩ := localBest_network (p := p) hyo
  obtain ⟨d, hd, hdk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := c)
    (Array.mem_append_left _ (Array.mem_append_left _ hc))
  refine ⟨d, hd, ?_⟩
  have := congrArg Prod.fst hdk
  simp only [sourceKey] at this
  rw [this, hcn]

end LeanBatfish.Model
