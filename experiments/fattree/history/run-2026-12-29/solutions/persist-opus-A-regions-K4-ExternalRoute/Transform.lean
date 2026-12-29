import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.PolicySoundD

/-!
# Routes through export and import

What `Bgp.exportRoute` and `Bgp.importRoute` do to a route, when the abstract interpreter
accepts the policies on the way.
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Policy

theorem preExport_props {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.asPath = r.asPath ∧ pre.communities = r.communities ∧ pre.nextHop = .discard ∧
    pre.network = r.network ∧ pre.generated = r.generated ∧ pre.bgp.isSome = true ∧ pre.nonRouting = false := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, cl, _, rfl⟩ := h
    simp [Route.asPath, Route.communities, hb]

theorem contains_filter {cs : CommunitySet} {p : Community → Bool} {x : Community} :
    (cs.filter p).contains x = true ↔ cs.contains x = true ∧ p x = true := by
  simp [CommunitySet.filter, CommunitySet.contains]

/-- The communities a session sends, of the route a policy wrote. -/
theorem post_comms (s : Bgp.Session) (o : Route) (hsend : s.localEnd.af.capabilities.sendCommunity = true)
    (hext : s.localEnd.af.capabilities.sendExtendedCommunity = false) (heb : s.isEbgp = true) (nh : Option Ip) (x : Community) :
    (Bgp.postExport s nh o).communities.contains x = true ↔
      o.communities.contains x = true ∧ x.isStandard = true ∧ x.isTransitive = true := by
  simp only [Bgp.postExport, Route.communities, hsend, hext, heb, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some, Bgp.dropNonTransitive, contains_filter]
  cases o.bgp <;> simp [and_assoc]

structure ExportOk (s : Bgp.Session) (r e : Route) (L : List Community) : Prop where
  net : e.network = r.network
  path : e.asPath = #[AsSet.single s.localAs] ++ r.asPath
  nh : e.nextHop = .ip s.localIp
  nonRouting : e.nonRouting = false
  generated : e.generated = r.generated
  bgp : e.bgp.isSome = true
  keep : ∀ x, x.isStandard = true → x.isTransitive = true → r.communities.contains x = true → e.communities.contains x = true
  bound : ∀ x, e.communities.contains x = true → r.communities.contains x = true ∨ x ∈ L

theorem export_props {c : Configuration} {s : Bgp.Session} {r e : Route}
    (h : Bgp.exportRoute c s r = .ok (some e))
    {P : RoutingPolicy} (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    {F : Facts} {L : List Community} {ao : EOut} (ha : aCall c F true L policyFuel P true = some ao)
    (hF : FactsOk c F (Bgp.policyContext c s .out r)) (hu : Policy.useOutputAttributesFor c = false)
    (hext : r.communities.contains extTag = true)
    (hsend : s.localEnd.af.capabilities.sendCommunity = true) (hsx : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    (heb : s.isEbgp = true) :
    ExportOk s r e L ∧ (∀ {aoD : TrialD.EOut} {eoD : Bool}, TrialD.aCall c F eoD L policyFuel P eoD = some aoD →
      (eoD = true → r.communities.contains TrialD.extTag = true) →
      TrialD.accExt aoD = true → e.communities.contains TrialD.extTag = true) := by
  unfold Bgp.exportRoute at h
  split at h
  rotate_left
  · simp [pure, Except.pure] at h
  · rename_i pre hpre
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := preExport_props hpre
    simp only [hP, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o ho
      split at h
      · simp [pure, Except.pure] at h
      · rename_i hacc
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hacc
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        have hS := process_sound ho ha rfl hu rfl hF (fun _ => hext) (by intro x hx; rw [p2]; exact hx)
          (by intro x hx; rw [p2] at hx; exact Or.inl hx) p6
        obtain ⟨hpath, ⟨hsub, hbound⟩, _, _⟩ := hS
        simp only [Prod.mk.injEq] at hpath
        obtain ⟨hpa, hnh, hgen⟩ := hpath
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [Bgp.postExport]; rw [process_network ho, p4]
        · simp only [Bgp.postExport, heb, ite_true, Route.asPath, Option.map_some, Option.getD_some]
          have e1 : (o.output.bgp.getD {}).asPath = o.output.asPath := by simp only [Route.asPath]; cases o.output.bgp <;> rfl
          rw [e1, hpa, p1]; rfl
        · simp only [Bgp.postExport, Route.nextHopIp?, hnh, p3, heb, ite_true]
        · simp only [Bgp.postExport]; rw [process_nonRouting ho, p7]
        · simp only [Bgp.postExport]; rw [hgen, p5]
        · simp [Bgp.postExport]
        · intro x hs ht hx
          rw [post_comms s _ hsend hsx heb]
          exact ⟨hsub x hx, hs, ht⟩
        · intro x hx
          rw [post_comms s _ hsend hsx heb] at hx
          exact hbound x hx.1
        · intro aoD eoD haD heoD hae
          have hSD := TrialD.process_sound ho haD rfl hu rfl hF heoD (by intro x hx; rw [p2]; exact hx)
            (by intro x hx; rw [p2] at hx; exact Or.inl hx) p6
          rw [post_comms s _ hsend hsx heb]
          refine ⟨hSD.2.2.1 hacc hae, rfl, rfl⟩

structure ImportOk (s : Bgp.Session) (x y : Route) (L : List Community) : Prop where
  net : y.network = x.network
  path : y.asPath = x.asPath
  nh : ∃ ip, x.nextHopIp? = some ip ∧ y.nextHop = .ip ip
  nonRouting : y.nonRouting = x.nonRouting
  generated : y.generated = x.generated
  bgp : y.bgp.isSome = true
  keep : ∀ c, x.communities.contains c = true → y.communities.contains c = true
  bound : ∀ c, y.communities.contains c = true → x.communities.contains c = true ∨ c ∈ L
  loop : Bgp.AsPath.containsAs x.asPath s.localAs = false

theorem import_props {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y))
    {P : RoutingPolicy} (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    {F : Facts} {L : List Community} {eo : Bool} {ao : EOut} (ha : aCall c F eo L policyFuel P eo = some ao)
    (hF : FactsOk c F (Bgp.policyContext c s .in x)) (hu : Policy.useOutputAttributesFor c = false)
    (heo : eo = true → x.communities.contains extTag = true) (heb : s.isEbgp = true) :
    ImportOk s x y L ∧ (accExt ao = true → y.communities.contains extTag = true) ∧
    (∀ {aoD : TrialD.EOut} {eoD : Bool}, TrialD.aCall c F eoD L policyFuel P eoD = some aoD →
      (eoD = true → x.communities.contains TrialD.extTag = true) →
      TrialD.accExt aoD = true → y.communities.contains TrialD.extTag = true) := by
  unfold Bgp.importRoute at h
  split at h
  rotate_left
  · simp [pure, Except.pure] at h
  · rename_i attrs hattrs
    split at h
    · simp [pure, Except.pure] at h
    · rename_i hloop
      split at h
      rotate_left
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i nhip hnh
        simp only [heb, ite_true, Bool.not_true, Bool.false_and] at h
        rw [hP] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at h
          split at h
          · rename_i hacc
            simp only [Option.some.injEq] at h
            subst h
            have hS := process_sound ho ha rfl hu rfl hF heo (by intro cc hc; simpa [Route.communities, hattrs, Bgp.policyContext] using hc)
              (by intro cc hc; left; simpa [Route.communities, hattrs, Bgp.policyContext] using hc) rfl
            obtain ⟨hpath, ⟨hsub, hbound⟩, hext, _, hbs, _⟩ := hS
            simp only [Prod.mk.injEq] at hpath
            obtain ⟨hpa, hnh', hgen⟩ := hpath
            refine ⟨⟨?_, ?_, ⟨nhip, hnh, ?_⟩, ?_, ?_, ?_, hsub, hbound, ?_⟩, fun hae => hext hacc hae, ?_⟩
            · rw [process_network ho]
            · rw [hpa]; simp [Route.asPath, hattrs]
            · rw [hnh']
            · rw [process_nonRouting ho]
            · rw [hgen]
            · exact hbs
            · simpa [Route.asPath, hattrs] using hloop
            · intro aoD eoD haD heoD hae
              have hSD := TrialD.process_sound ho haD rfl hu rfl hF heoD (by intro cc hc; simpa [Route.communities, hattrs, Bgp.policyContext] using hc)
                (by intro cc hc; left; simpa [Route.communities, hattrs, Bgp.policyContext] using hc) rfl
              exact hSD.2.2.1 hacc hae
          · cases h

end Company.Trial
