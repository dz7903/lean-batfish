import experiments.fattree.runs.trial.Sound
import experiments.fattree.runs.trial.QSortMem

/-!
# What edits and BGP transfers do to a route
-/

namespace Company.Abs

open LeanBatfish LeanBatfish.Policy

/-- The literal of the last `SetCommunities` (edits are kept newest first). -/
def lastComms : List Edit → Option (Array Community)
  | [] => none
  | .comms L :: _ => some L
  | _ :: es => lastComms es

theorem applyEdits_fields (orig : Route) : ∀ (es : List Edit) (o : Route),
    (applyEdits orig es o).network = o.network ∧ (applyEdits orig es o).nextHop = o.nextHop ∧
    (applyEdits orig es o).protocol = o.protocol ∧ (applyEdits orig es o).nonRouting = o.nonRouting ∧
    (applyEdits orig es o).nonForwarding = o.nonForwarding ∧
    (applyEdits orig es o).generated = o.generated ∧ (applyEdits orig es o).admin = o.admin ∧
    (applyEdits orig es o).asPath = o.asPath ∧ (applyEdits orig es o).bgp.isSome = o.bgp.isSome := by
  intro es o
  induction es with
  | nil => simp [applyEdits]
  | cons e es ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    cases e <;> simp [applyEdits, applyEdit, Route.modifyBgp, Route.asPath, h1, h2, h3, h4, h5, h6, h7, h9] <;>
      simp [Route.asPath] at h8 <;> cases hb : (applyEdits orig es o).bgp <;> simp_all

theorem applyEdits_comms (orig : Route) : ∀ (es : List Edit) (o : Route), o.bgp.isSome →
    (applyEdits orig es o).communities =
      match lastComms es with
      | some L => unionComms orig.communities L
      | none => o.communities := by
  intro es o ho
  induction es with
  | nil => simp [applyEdits, lastComms]
  | cons e es ih =>
    have hs := (applyEdits_fields orig es o).2.2.2.2.2.2.2.2
    cases e with
    | comms L =>
      simp only [applyEdits, applyEdit, lastComms, Route.communities, Route.modifyBgp]
      cases hb : (applyEdits orig es o).bgp with
      | none => rw [hb] at hs; simp [ho] at hs
      | some b => simp
    | lp v =>
      simp only [applyEdits, applyEdit, lastComms]
      rw [← ih]; simp only [Route.communities, Route.modifyBgp]
      cases (applyEdits orig es o).bgp <;> simp
    | metric v =>
      simp only [applyEdits, applyEdit, lastComms]
      rw [← ih]; rfl

/-! ## Membership in community sets -/

theorem mem_ofArray (cs : Array Community) (x : Community) :
    (CommunitySet.ofArray cs).contains x = cs.contains x := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only
  have key : ∀ (l : List Community) (acc : Array Community),
      (l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc).contains x =
        (acc.contains x || l.contains x) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons c l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      split
      · rename_i h
        have : acc.back? = some c := by simpa using h
        have hc : acc.contains c = true := by
          rw [Array.back?_eq_some_iff] at this
          obtain ⟨ys, rfl⟩ := this
          simp
        by_cases hx : x = c
        · subst hx; simp only [Array.contains_iff_mem] at hc; simp [hc]
        · simp [List.contains_cons, hx]
      · by_cases hx : x = c
        · subst hx; simp
        · simp [List.contains_cons, hx, Array.contains_push]
  rw [← Array.foldl_toList, key]
  simp only [Array.contains_empty, Bool.false_or]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, Array.contains_iff_mem, Array.mem_toList_iff]
  exact Company.QS.mem_qsort cs _ x

theorem mem_unionComms (input : CommunitySet) (L : Array Community) (x : Community) :
    (unionComms input L).contains x = (input.contains x || L.contains x) := by
  unfold unionComms
  rw [mem_ofArray]
  simp only [List.foldl_toArray', List.foldl_cons, List.foldl_nil, Array.contains_append,
    Array.contains_empty, Bool.false_or]
  rw [show (CommunitySet.ofArray L).toArray.contains x = (CommunitySet.ofArray L).contains x from rfl, mem_ofArray]
  rfl

/-! ## Export and import -/

theorem exportRoute_some {c : Configuration} {s : Bgp.Session} {r e : Route}
    (h : Bgp.exportRoute c s r = .ok (some e)) :
    ∃ pre pol o, Bgp.preExport s r = some pre ∧ c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
      Policy.process (Bgp.policyContext c s .out r) pol pre = .ok o ∧ o.accepted = true ∧
      e = Bgp.postExport s r.nextHopIp? o.output := by
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s r with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    simp only [hpre] at h
    cases hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => simp [hpol, throw, throwThe, MonadExceptOf.throw] at h
    | some pol =>
      simp only [hpol, bind, Except.bind] at h
      cases ho : Policy.process (Bgp.policyContext c s .out r) pol pre with
      | error e => simp [ho] at h
      | ok o =>
        simp only [ho] at h
        by_cases hacc : o.accepted = true
        · simp [hacc, pure, Except.pure] at h
          exact ⟨pre, pol, o, rfl, rfl, ho, hacc, h.symm⟩
        · simp [hacc, pure, Except.pure] at h

/-- The route `importRoute` hands to the import policy. -/
def importBase (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  { r with
    admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip,
    protocol := if s.isEbgp then .bgp else .ibgp
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
      originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem importRoute_some {c : Configuration} {s : Bgp.Session} {r z : Route}
    (h : Bgp.importRoute c s r = .ok (some z)) :
    ∃ attrs nhip, r.bgp = some attrs ∧ r.nextHopIp? = some nhip ∧
      ((s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none ∧ z = importBase s r attrs nhip) ∨
       (∃ pol o, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
         Policy.process (Bgp.policyContext c s .in r) pol (importBase s r attrs nhip) = .ok o ∧
         o.accepted = true ∧ z = o.output)) := by
  unfold Bgp.importRoute at h
  cases hb : r.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    split at h
    · simp [pure, Except.pure] at h
    · cases hn : r.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hn] at h
        refine ⟨attrs, nhip, rfl, rfl, ?_⟩
        split at h
        · rename_i hp
          left
          simp [pure, Except.pure] at h
          exact ⟨hp, by rw [← h]; rfl⟩
        · rename_i pol hp
          right
          simp only [bind, Except.bind] at h
          cases ho : Policy.process (Bgp.policyContext c s .in r) pol (importBase s r attrs nhip) with
          | error e =>
            have : Policy.process (Bgp.policyContext c s .in r) pol _ = _ := ho
            simp only [importBase] at this
            simp [this] at h
          | ok o =>
            have ho' := ho
            simp only [importBase] at ho'
            simp only [ho', pure, Except.pure] at h
            by_cases hacc : o.accepted = true
            · simp [hacc] at h
              exact ⟨pol, o, hp, ho, hacc, h.symm⟩
            · simp [hacc] at h

end Company.Abs
