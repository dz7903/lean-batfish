import LeanBatfishLib

/-!
# Router updates that never fail, from the links' conditions

`LeanBatfish.Model.step_ok` needs every policy of a router to pass `Policy.callOk`, which
rejects community lists of several lines (`CommunitySetMatchExpr.acl`), used by many routers of
the fat trees (`NOTES.md`, blocker 2). Here the policies of the BGP sessions need only never
fail on a route: `Ok (transfer …)` for every route, what a link condition with `Err = False`
gives (`ok_of_triple_false`). The other parts are those of a fat-tree router: no OSPF, IS-IS,
conditional statics, generated routes, announcements, aggregates or add-path, and no input.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Policy Std.WP

/-- A triple whose error condition is `False` says that the computation succeeds. -/
theorem ok_of_triple_false {α : Type} {x : EvalM α} {Q : α → Prop}
    (h : Triple x True Q (fun _ => False)) : Ok x := by
  obtain ⟨a, ha, _⟩ := Smt.of_triple_ok h
  exact ⟨a, ha⟩

/-- A transfer that succeeds on every route: export succeeds, and so does import of what is
exported. -/
theorem export_import_ok {cu cv : Configuration} {s : Bgp.Session}
    (h : ∀ x, Ok (Smt.transfer cu cv s x)) (x : Route) :
    Ok (Bgp.exportRoute cu s.reverse x) ∧
      ∀ e, Bgp.exportRoute cu s.reverse x = .ok (some e) → Ok (Bgp.importRoute cv s e) := by
  obtain ⟨o, ho⟩ := h x
  unfold Smt.transfer at ho
  refine ⟨?_, fun e he => ?_⟩
  · cases hx : Bgp.exportRoute cu s.reverse x with
    | error m => rw [hx] at ho; cases ho
    | ok a => exact ⟨a, rfl⟩
  · rw [he] at ho
    exact ⟨o, ho⟩

/-- What a fat-tree router needs for its update not to fail. -/
structure RouterOk2 (net : Array Router) (r : Router) : Prop where
  redistribute : ∀ p, r.bgp = some p → ∀ pol mech x, Ok (Bgp.redistribute r.config p pol mech x)
  noOspf : r.ospf = none
  noIsis : r.isis = none
  noStatics : r.conditionalStatics = #[]
  noGenerated : r.vrf.generatedRoutes = #[]
  noAnnouncements : r.announcements = #[]
  aggregates : ∀ p, r.bgp = some p → ∀ cs main, Ok (Bgp.aggregateRoutes r.config p cs main)
  noAddPath : r.addPathSessions = #[]
  links : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧
    k.config.exportBgpFromBgpRib = true ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    ∀ x, Ok (Smt.transfer k.config r.config l.session x)

theorem exportPairs_ok2 {k : Router} {s : Bgp.Session} (hb : k.config.exportBgpFromBgpRib = true)
    (hx : ∀ x, Ok (Bgp.exportRoute k.config s x)) (ks : RouterState) :
    Ok (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · refine ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bind (hx r) fun _ _ => ok_pure _
      · exact ok_pure _
    · simp only [hb, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem exports_ok2 {k : Router} {s : Bgp.Session} (hb : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    (hx : ∀ x, Ok (Bgp.exportRoute k.config s x)) (ks : RouterState) :
    Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · refine ok_bind (exportPairs_ok2 hb hx ks) fun pairs _ => ?_
    refine ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    · rw [hgen]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

/-- What a neighbor exports over a session (from its BGP RIB, without additional paths or routes
generated for the session) was exported route by route. -/
theorem mem_exports {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hb : k.config.exportBgpFromBgpRib = true) (hadd : s.additionalPaths = false)
    (hgen : s.localEnd.peer.generatedRoutes = #[])
    (h : k.exports ks s = .ok xs) {y : Route} (hy : y ∈ xs) :
    ∃ x, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := ok_bind_inv h
    obtain ⟨sent, hsent, h⟩ := ok_bind_inv h
    rw [hgen] at h
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq] at h
    subst h
    simp only [Array.foldl_empty] at hy
    obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := Reasoning.mem_collect hsent hy
    simp only [] at hzs
    split at hzs
    · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
    simp [bind, Except.bind, pure, Except.pure] at hzs
    subst hzs
    have hyr : y = r' := by simpa using hy
    subst hyr
    -- The pair comes from the BGP RIB.
    unfold Router.exportPairs at hpairs
    split at hpairs
    case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
    case h_1 =>
      obtain ⟨fromRib, hrib, hpairs⟩ := ok_bind_inv hpairs
      simp only [hb, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Array.append_empty] at hpairs
      subst hpairs
      obtain ⟨r0, _, ws, hws, hq⟩ := Reasoning.mem_collect hrib (Array.mem_toList_iff.mp hq)
      split at hws
      · obtain ⟨o, ho, hws⟩ := ok_bind_inv hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r'' =>
          simp at hq
          obtain ⟨_, rfl⟩ := hq
          exact ⟨r0, ho⟩
      · simp [pure, Except.pure] at hws; subst hws; simp at hq

theorem bgpStep_ok2 {net : Array Router} {r : Router} (h : RouterOk2 net r)
    (X : Nat → RouterState) (old : RouterState) (oldMain : Rib) :
    Ok (r.bgpStep net X old oldMain #[]) := by
  unfold Router.bgpStep
  split
  · rename_i p hp
    refine ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro nm _
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind r.config.routingPolicies.find? with
      | none => exact ok_pure _
      | some pol =>
        exact collect_ok fun x _ => ok_ret_toArray (h.redistribute p hp pol mech x)
    refine ok_bind (by rw [h.noAnnouncements]; exact ok_pure _) fun _ _ => ?_
    refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hb, hadd, hgen, hxf⟩ := h.links l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      have hex := fun x => (export_import_ok hxf x).1
      refine ok_bind (exports_ok2 hb hadd hgen hex _) fun xs hxs => ?_
      refine collect_ok fun y hy => ok_ret_toArray ?_
      obtain ⟨x, hx⟩ := mem_exports hb hadd hgen hxs (Array.mem_toList_iff.mp hy)
      exact (export_import_ok hxf x).2 y hx
    refine ok_bind (ok_pure _) fun _ _ => ?_
    refine ok_bind (h.aggregates p hp _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pure _

/-- **A fat-tree router's update never fails**, without input. -/
theorem step_ok2 {net : Array Router} {r : Router} (h : RouterOk2 net r)
    (X : Nat → RouterState) : Ok (r.step net X #[]) := by
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, h.noOspf]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.isisStep, h.noIsis]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (bgpStep_ok2 h X _ _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.activeStatics, h.noStatics]; exact ok_pure _)
    fun _ _ => ?_
  refine ok_bind (by simp only [Router.generated, h.noGenerated]; exact ok_pure _)
    fun _ _ => ?_
  refine ok_bind (by rw [h.noAddPath]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [h.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

end FatTree.Trial
