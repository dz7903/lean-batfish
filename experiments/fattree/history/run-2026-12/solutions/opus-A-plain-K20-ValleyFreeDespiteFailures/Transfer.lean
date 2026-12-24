import experiments.fattree.runs.trial.Checks

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model

set_option linter.unusedSimpArgs false

def CommOk (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- What the checks give about a link. -/
structure LinkFacts (i : Nat) (l : BgpLink) : Prop where
  lt : l.sender < 500
  ne : l.sender ≠ i
  ebgp : l.session.isEbgp = true
  imp : l.session.localEnd.af.importPolicy = none
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  sc : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  sec : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  addp : l.session.reverse.additionalPaths = false
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  exp : acceptAllExport (rtr l.sender) l.session.reverse = true
  das : dOfAs l.session.reverse.localAs = dist l.sender
  dlas : dOfAs l.session.localAs = dist i
  tas : tierOfAs N l.session.reverse.localAs = tierN l.sender
  tk : (tierN l.sender).isSome = true
  ti : (tierN i).isSome = true
  a0k : (l.session.reverse.localAs = A0) ↔ (l.sender = e00)
  a0i : (l.session.localAs = A0) ↔ (i = e00)
  dle : dist i ≤ dist l.sender + 1
  dT : dist i = dist l.sender + 1 → ∃ ti, tierN i = some ti ∧ T l.sender ++ [ti] = T i
  res : ∃ b ∈ (rtr i).base, b.nonRouting = false ∧ b.nonForwarding = false ∧
    b.network = Prefix.make l.session.reverse.localIp b.network.len
  uniq : ((rtr i).bgpLinks.filter (·.session.remoteIp == l.session.remoteIp)).size = 1
  adv : l.session.reverse.advertiseInactive = true

theorem linkFacts {i : Nat} {l : BgpLink} (h : linkB i l = true) : LinkFacts i l := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true', Option.isNone_iff_eq_none, Array.isEmpty_iff, Bool.or_eq_true,
    Array.any_eq_true', and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h17, h17', h18, h18', h19, h20, h21, h22, h23⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_, ?_, h19, ?_, ?_, h22, h23⟩
  · constructor
    · intro h; rcases h17 with h17 | h17; exact absurd h h17; exact h17
    · intro h; rcases h17' with h17 | h17; exact absurd h h17; exact h17
  · constructor
    · intro h; rcases h18 with h18 | h18; exact absurd h h18; exact h18
    · intro h; rcases h18' with h18 | h18; exact absurd h h18; exact h18
  · intro hd
    rcases h20 with h20 | h20
    · exact absurd hd h20
    · revert h20
      cases hti : tierN i with
      | none => intro h; cases h
      | some ti => intro h; exact ⟨ti, rfl, beq_iff_eq.mp h⟩
  · obtain ⟨b, hb, hb'⟩ := h21
    exact ⟨b, hb, hb'⟩

theorem getD_asPath (r : Route) : (r.bgp.getD {}).asPath = (Option.map (fun x => x.asPath) r.bgp).getD #[] := by
  cases h : r.bgp <;> simp [h]

theorem preExport_spec {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    ∃ attrs, r.bgp = some attrs ∧ pre.network = r.network ∧ pre.generated = r.generated ∧
      pre.asPath = r.asPath ∧ pre.nextHopIp? = none ∧ pre.nonRouting = false ∧
      (pre.protocol = .bgp ∨ pre.protocol = .ibgp) := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨attrs, ha, h⟩ := h
  refine ⟨attrs, ha, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cl, _, hpre⟩ := h
  subst hpre
  simp only [Route.asPath, Route.nextHopIp?, ha, Option.map_some, Option.getD_some, true_and]
  split <;> simp

theorem preExport_some {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hc : CommOk r) : ∃ pre, Bgp.preExport s r = some pre := by
  unfold CommOk Route.communities at hc
  rw [hb] at hc
  simp only [Option.map_some, Option.getD_some] at hc
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hb, he, hm, hc.1, hc.2, Bgp.allowAsPathOut, guard, Option.bind_eq_bind]

theorem export_spec {k : Router} {s : Bgp.Session} {r x : Route}
    (hk : acceptAllExport k s = true) (h : Bgp.exportRoute k.config s r = .ok (some x)) :
    ∃ pre, Bgp.preExport s r = some pre ∧ x = Bgp.postExport s r.nextHopIp? pre := by
  unfold acceptAllExport at hk
  split at hk
  next P hP =>
    unfold Bgp.exportRoute at h
    split at h
    next _ pre hpre =>
      simp only [hP] at h
      have hproc := process_acceptAll (Bgp.policyContext k.config s .out r) P hk pre
      simp only [hproc, bind, Except.bind, pure, Except.pure, Bool.not_true] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
      exact ⟨pre, hpre, h.symm⟩
    next => simp [pure, Except.pure] at h
  next => cases hk

theorem export_ok {k : Router} {s : Bgp.Session} {r pre : Route}
    (hk : acceptAllExport k s = true) (hpre : Bgp.preExport s r = some pre) :
    Bgp.exportRoute k.config s r = .ok (some (Bgp.postExport s r.nextHopIp? pre)) := by
  unfold acceptAllExport at hk
  split at hk
  next P hP =>
    unfold Bgp.exportRoute
    have hproc := process_acceptAll (Bgp.policyContext k.config s .out r) P hk pre
    simp [hpre, hP, hproc, bind, Except.bind, pure, Except.pure]
  next => cases hk

/-- What a router receives over a link from the export of `r`. -/
structure Received (l : BgpLink) (r y : Route) : Prop where
  network : y.network = r.network
  generated : y.generated = r.generated
  asPath : y.asPath = #[AsSet.single l.session.reverse.localAs] ++ r.asPath
  noLoop : Bgp.AsPath.containsAs y.asPath l.session.localAs = false
  comm : CommOk y
  protocol : y.protocol = .bgp
  weight : (y.bgp.getD {}).weight = 0
  lp : (y.bgp.getD {}).localPreference = 100
  mech : (y.bgp.getD {}).originMechanism = .learned
  from_ : (y.bgp.getD {}).receivedFrom = .ip l.session.remoteIp
  some_ : y.bgp.isSome = true
  nonRouting : y.nonRouting = false
  nextHop : y.nextHop = .ip l.session.reverse.localIp

theorem import_spec {i : Nat} {l : BgpLink} (hl : LinkFacts i l) {x y : Route}
    (h : Bgp.importRoute (rtr i).config l.session x = .ok (some y)) :
    ∃ attrs, x.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath l.session.localAs = false ∧
      ∃ nh, x.nextHopIp? = some nh ∧
      y = { x with admin := Bgp.adminCost l.session.localEnd.process .bgp, nextHop := .ip nh,
                   protocol := .bgp
                   bgp := some { attrs with
                     receivedFrom := .ip l.session.remoteIp, srcProtocol := some .bgp,
                     originMechanism := .learned,
                     receivedFromRouteReflectorClient := false } } := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hloop : Bgp.AsPath.containsAs attrs.asPath l.session.localAs = true
    · simp [hloop, pure, Except.pure] at h
    · simp only [hloop, Bool.false_eq_true, ↓reduceIte] at h
      cases hnh : x.nextHopIp? with
      | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nh =>
        simp [hnh, hl.imp, hl.ebgp, pure, Except.pure] at h
        exact ⟨attrs, rfl, by simpa using hloop, nh, rfl, h.symm⟩

theorem received_spec {i : Nat} {l : BgpLink} (hl : LinkFacts i l) {r x y : Route}
    (hx : Bgp.exportRoute (rtr l.sender).config l.session.reverse r = .ok (some x))
    (hy : Bgp.importRoute (rtr i).config l.session x = .ok (some y)) : Received l r y := by
  obtain ⟨pre, hpre, rfl⟩ := export_spec hl.exp hx
  obtain ⟨attrs, hb, hn, hg, ha, hnh, hnr, hp⟩ := preExport_spec hpre
  obtain ⟨xattrs, hxb, hloop, nh, hnh', rfl⟩ := import_spec hl hy
  have hrev : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using hl.ebgp
  simp only [Bgp.postExport, hrev, hnh, hl.sc, hl.sec] at hxb hnh' hloop ⊢
  simp only [Option.some.injEq, ite_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hxb hnh' hloop
  subst hxb
  have hnh2 : nh = l.session.reverse.localIp := by
    simp [Route.nextHopIp?] at hnh'; exact hnh'.symm
  subst hnh2
  refine ⟨hn, hg, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hnr, rfl⟩
  · simp only [Route.asPath] at ha ⊢; simp [getD_asPath, ha]
  · simp only [Route.asPath] at ha ⊢; simpa [getD_asPath, ha] using hloop
  · simp [CommOk, Route.communities, Bgp.dropNonTransitive, CommunitySet.filter,
      CommunitySet.contains]

theorem received_exists {i : Nat} {l : BgpLink} (hl : LinkFacts i l) {r : Route}
    (hb : r.bgp.isSome = true) (hc : CommOk r)
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ r.asPath)
      l.session.localAs = false) :
    ∃ x y, Bgp.exportRoute (rtr l.sender).config l.session.reverse r = .ok (some x) ∧
      Bgp.importRoute (rtr i).config l.session x = .ok (some y) := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  have hrev : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using hl.ebgp
  obtain ⟨pre, hpre⟩ := preExport_some hattrs hrev hl.mode hc
  obtain ⟨attrs', hb', hn, hg, ha, hnh, hnr, hp⟩ := preExport_spec hpre
  suffices ∃ y, Bgp.importRoute (rtr i).config l.session (Bgp.postExport l.session.reverse r.nextHopIp? pre) = .ok (some y) by
    obtain ⟨y, hy⟩ := this; exact ⟨_, y, export_ok hl.exp hpre, hy⟩
  unfold Bgp.importRoute
  simp only [Bgp.postExport, hrev, hnh, hl.sc, hl.sec, hl.imp, hl.ebgp]
  have : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ (pre.bgp.getD {}).asPath)
      l.session.localAs = false := by
    simp only [Route.asPath] at ha hloop; rw [getD_asPath, ha]; exact hloop
  simp [this, Route.nextHopIp?, pure, Except.pure]

end FatTree.Plain.K20.Proof
