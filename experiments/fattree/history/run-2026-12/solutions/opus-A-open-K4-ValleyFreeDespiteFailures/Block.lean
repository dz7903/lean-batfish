import LeanBatfishLib

/-!
# Blocks with arbitrary external input

`LeanBatfish.Model.step_block` with the condition on what peers outside the network announce
replaced by a condition on what the router imports of it: every route it imports from outside
fits.
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model Reasoning Policy Std.Do

set_option linter.deprecated.syntax false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- What router `r` imports from peers outside the network, of input `input`, fits `V`. -/
def ExtFits (block : Prefix → Bool) (V : Array Route) (r : Router) (input : Input) : Prop :=
  ∀ a ∈ input, ∀ e, r.externalPeers.find? (·.1 == a.1) = some e → ∀ z,
    Bgp.importRoute r.config e.2 a.2 = .ok (some z) → Fits block V z

theorem bgpCandidates_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {p : BgpProcess} (hp : r.bgp = some p) {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    (hc : bgpBlockB N block U menu r = true) (hold : KeepsBlock block (U r.index) old)
    (hinput : ExtFits block (U r.index) r input)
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
      exact hinput (ip, x) (Array.mem_toList_iff.mp he) (ip', s) he' y (mem_ret_toArray hzs hy)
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

theorem bgpStep_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {res : Array Route × Array Route}
    (h : r.bgpStep N.routers X old oldMain input = .ok res)
    (hc : bgpBlockB N block U menu r = true) (hold : KeepsBlock block (U r.index) old)
    (hinput : ExtFits block (U r.index) r input)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    Every (Fits block (U r.index)) res.1 ∧ Every (Fits block (U r.index)) res.2 := by
  cases hp : r.bgp with
  | none =>
    unfold Router.bgpStep at h
    simp [hp, pure, Except.pure] at h; subst h; simp
  | some p =>
    obtain ⟨cands, hc', rfl⟩ := Router.bgpStep_cands hp h
    have hcands := bgpCandidates_block hp hc' hc hold hinput hlinks
    exact ⟨fun y hy => hcands y (mem_selectBgp (Or.inl hy)),
      fun y hy => hcands y (mem_selectBgp (Or.inr hy))⟩

theorem step_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step N.routers X input = .ok st) (hc : N.blockRouterCheck block U menu r = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hinput : ExtFits block (U r.index) r input)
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
  have hb := bgpStep_block hbgpStep hbgpc hold hinput hbgp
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


theorem fits_transform2 {block : Prefix → Bool} {Uin Uout : Array Route}
    {f : Route → EvalM (Option Route)}
    (hnet : ∀ x y, f x = .ok (some y) → y.network = x.network)
    (hU : inU block Uin (fun x => fitsOpt block Uout (f x)) = true)
    {x y : Route} (hx : Fits block Uin x) (hy : f x = .ok (some y)) : Fits block Uout y := by
  intro hyin
  have hxin : InBlock block x := by
    show block x.network = true; rw [← hnet x y hy]; exact hyin
  exact fits_of_fitsOpt (of_inU hU (hx hxin) hxin) hy hyin

/-- What the BGP RIB may select among, with the router's old state in `Uold` and the
candidates checked against `Uout`. -/
theorem bgpCandidates_fit {block : Prefix → Bool} {U : Nat → Array Route} {Uold Uout : Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {p : BgpProcess} (hp : r.bgp = some p) {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    (hann : ∀ a ∈ r.announcements, outsideB block a.network = true)
    (hagg : ∀ a ∈ p.aggregates, outsideB block a.network = true)
    (horigc : (bgpOrigination r.config p).all (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => inU block Uold fun x =>
            fitsOpt block Uout (Bgp.redistribute r.config p pol mech x)
        | none => true) = true)
    (hlk : ∀ l ∈ r.bgpLinks, (match N.routers[l.sender]? with
        | some k =>
          !l.session.reverse.additionalPaths &&
            l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
            inU block (U l.sender) (sendFitsB block Uout k l.session.reverse r.config l.session)
        | none => true) = true)
    (hold : KeepsBlock block Uold old)
    (hinput : ExtFits block Uout r input)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    Every (Fits block Uout) cands := by
  have hold' := Every.ofKeeps hold
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have horig' : Every (Fits block Uout) originated := by
    intro y hy
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hy
    have hc := List.all_eq_true.mp horigc (name, mech) (by simpa [bgpOrigination] using hnm)
    simp only [] at hzs hc
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      rw [hpol] at hc
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact fits_transform2 (fun _ _ h => redistribute_network h) hc
        (hold'.1 x (Array.mem_toList_iff.mp hx)) (mem_ret_toArray hws hy)
  have hannd' : Every (Fits block Uout) announced := by
    intro y hy
    obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
    refine fits_of_outside ?_
    show ¬ block y.network = true
    rw [announcementRoute_network (mem_ret_toArray hzs hy)]
    exact outside_of_outsideB (hann a (Array.mem_toList_iff.mp ha))
  have hrecv' : Every (Fits block Uout) received := by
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
  have hextl' : Every (Fits block Uout) external := by
    intro y hy
    obtain ⟨⟨ip, x⟩, he, zs, hzs, hy⟩ := mem_collect hextl hy
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i ip' s he'
      exact hinput (ip, x) (Array.mem_toList_iff.mp he) (ip', s) he' y (mem_ret_toArray hzs hy)
  have haggs' : Every (Fits block Uout) aggs := by
    intro y hy
    obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network haggs y hy
    refine fits_of_outside ?_
    show ¬ block y.network = true
    rw [hnet]; exact outside_of_outsideB (hagg a ha)
  have hcands : Every (Fits block Uout) (evictSameSource (localBest p originated ++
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

end FatTree.Open.K4.Trial
