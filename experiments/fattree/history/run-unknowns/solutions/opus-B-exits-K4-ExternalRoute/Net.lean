import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.StepOkK

/-!
# How routes for the prefix move: the policies' effect, from the checks
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree.Abs FatTree.Comm

/-! ## Tracked communities -/

theorem mem_subs {α : Type} (f : α → Bool) : ∀ l : List α, l.filter f ∈ subs l
  | [] => by simp [subs]
  | x :: xs => by
    simp only [subs, List.mem_append, List.mem_map]
    by_cases h : f x
    · right; exact ⟨_, mem_subs f xs, by simp [List.filter_cons, h]⟩
    · left; simpa [List.filter_cons, h] using mem_subs f xs

theorem bitsOf_mem (C : CommunitySet) : bitsOf C ∈ subs T := mem_subs _ T

theorem contains_bitsOf {C : CommunitySet} {c : Community} (hc : c ∈ T) :
    (bitsOf C).contains c = C.contains c := by
  unfold bitsOf
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem, List.mem_filter, hc]

theorem contains_plus {P : List Community} {L : Option (Array Community)} {c : Community}
    (hc : c ∈ T) :
    (plus P L).contains c = match L with
      | none => P.contains c
      | some L => P.contains c || L.contains c := by
  cases L with
  | none => rfl
  | some L =>
    unfold plus
    apply Bool.eq_iff_iff.mpr
    simp [List.contains_iff_mem, List.mem_filter, hc]

theorem contains_commsOf {orig out0 : Route} {L : Option (Array Community)} {c : Community} :
    (commsOf orig out0 L).contains c = match L with
      | none => out0.communities.contains c
      | some L => orig.communities.contains c || L.contains c := by
  cases L with
  | none => rfl
  | some L =>
    simp only [commsOf, contains_ofArray, List.foldl_toArray', List.foldl_cons, List.foldl_nil,
      Array.contains_append]
    rw [show (CommunitySet.ofArray L).toArray.contains c = (CommunitySet.ofArray L).contains c from rfl,
      contains_ofArray]
    simp [CommunitySet.contains]

/-- The tracked communities after a policy that set `L`, on a route whose output starts with the
original's communities. -/
theorem contains_after {orig out0 : Route} {P : List Community} {L : Option (Array Community)}
    (hP : ∀ c ∈ T, orig.communities.contains c = P.contains c)
    (h0 : out0.communities = orig.communities) :
    ∀ c ∈ T, (commsOf orig out0 L).contains c = (plus P L).contains c := by
  intro c hc
  rw [contains_commsOf, contains_plus hc]
  cases L with
  | none => simp [h0, hP c hc]
  | some L => simp [hP c hc]

theorem T_standard : ∀ c ∈ T, c.isStandard = true ∧ c.isTransitive = true := by decide

/-! ## One link -/

theorem preExport_facts {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.communities = r.communities ∧ pre.asPath = r.asPath ∧ pre.bgp.isSome = true ∧
      pre.nextHop = .discard ∧ pre.network = r.network ∧ pre.generated = r.generated := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨attrs, hb, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  subst h
  simp [Route.communities, Route.asPath, hb]

theorem ctxOk_of {c : Configuration} {ctx : Context} {P : List Community}
    {named : List (String × Bool)}
    (hc : ctx.config = c) (hout : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp)
    (hP : ∀ x ∈ T, ctx.original.communities.contains x = P.contains x)
    (hn : ∀ nm b l, named.lookup nm = some b → c.routeFilterLists.find? nm = some l →
      l.permits ctx.original.network = b := by simp) :
    CtxOk (absIn c P named) ctx :=
  ⟨hc, hout, hk, hP, by simp [absIn], hn⟩

theorem postExport_comms {s : Bgp.Session} (nh : Option Ip) (r : Route) (hebgp : s.isEbgp = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true) {y : Community} (hy : y ∈ T) :
    (Bgp.postExport s nh r).communities.contains y = r.communities.contains y := by
  obtain ⟨hs, ht⟩ := T_standard y hy
  cases hb : r.bgp <;>
    simp [Bgp.postExport, Route.communities, hb, hebgp, hsc, Bgp.dropNonTransitive, contains_filter, hs, ht] <;>
    split <;> simp [contains_filter, hs, ht]

theorem postExport_asPath {s : Bgp.Session} (nh : Option Ip) (r : Route) (hebgp : s.isEbgp = true) :
    (Bgp.postExport s nh r).asPath = #[AsSet.single s.localAs] ++ r.asPath := by
  cases hb : r.bgp <;> simp [Bgp.postExport, Route.asPath, hb, hebgp]

theorem export_facts {c : Configuration} {s : Bgp.Session} {r0 x : Route} {P : List Community}
    (hP : ∀ x ∈ T, r0.communities.contains x = P.contains x)
    (hout : useOutputAttributesFor c = false)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true) (hebgp : s.isEbgp = true)
    (hex : Bgp.exportRoute c s r0 = .ok (some x)) {pe : RoutingPolicy}
    (hpe : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pe) {acc : Bool}
    {L : Option (Array Community)} (habs : absProcess (absIn c P) pe = some (acc, L)) :
    acc = true ∧ (∀ y ∈ T, x.communities.contains y = (plus P L).contains y) ∧
      x.asPath = #[AsSet.single s.localAs] ++ r0.asPath ∧ x.network = r0.network ∧
      x.nextHop = .ip s.localIp ∧ x.generated = r0.generated ∧ x.bgp.isSome = true := by
  unfold Bgp.exportRoute at hex
  cases hpre : Bgp.preExport s r0 with
  | none => simp [hpre, pure, Except.pure] at hex
  | some pre =>
    obtain ⟨pc, pa, pb, pn, pnet, pg⟩ := preExport_facts hpre
    simp only [hpre, hpe] at hex
    obtain ⟨o, ho, hex⟩ := bind_ok hex
    have hs := process_sound (ctxOk_of rfl (by simp [Bgp.policyContext, hout]) rfl (fun y hy => hP y hy)) pb ho habs
    obtain ⟨hacc, hpath, hbgp, hcomm, hnh, hgen⟩ := hs
    have onet := process_network ho
    split at hex
    · simp [pure, Except.pure] at hex
    · rename_i hacc'
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hex
      subst hex
      refine ⟨by simpa [hacc] using hacc', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rw [postExport_comms _ _ hebgp hsc hy, hcomm]
        exact contains_after (orig := r0) (out0 := pre) (L := L) hP pc y hy
      · rw [postExport_asPath _ _ hebgp, hpath, pa]
      · show o.output.network = r0.network
        rw [onet, pnet]
      · simp [Bgp.postExport, hnh, pn, Route.nextHopIp?, hebgp]
      · simp [Bgp.postExport, hgen, pg]
      · simp [Bgp.postExport]

theorem import_facts {c : Configuration} {s : Bgp.Session} {x y : Route} {P : List Community}
    {named : List (String × Bool)}
    (hn : ∀ nm b l, named.lookup nm = some b → c.routeFilterLists.find? nm = some l →
      l.permits x.network = b)
    (hP : ∀ z ∈ T, x.communities.contains z = P.contains z)
    (hout : useOutputAttributesFor c = false)
    (him : Bgp.importRoute c s x = .ok (some y)) {pi : RoutingPolicy}
    (hpi : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pi) {acc : Bool}
    {L : Option (Array Community)} (habs : absProcess (absIn c P named) pi = some (acc, L)) :
    acc = true ∧ (∀ z ∈ T, y.communities.contains z = (plus P L).contains z) ∧
      y.asPath = x.asPath ∧ y.network = x.network ∧
      (∀ ip, x.nextHopIp? = some ip → y.nextHop = .ip ip) ∧ y.generated = x.generated ∧
      y.bgp.isSome = true := by
  unfold Bgp.importRoute at him
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at him
  | some attrs =>
    simp only [hb] at him
    split at him
    · simp [pure, Except.pure] at him
    · cases hnh : x.nextHopIp? with
      | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at him
      | some nhip =>
        simp only [hnh, hpi] at him
        obtain ⟨o, ho, him⟩ := bind_ok him
        have hs := process_sound (ctxOk_of rfl (by simp [Bgp.policyContext, hout]) rfl
          (fun z hz => hP z hz) hn) (by simp) ho habs
        obtain ⟨hacc, hpath, hbgp, hcomm, hnh', hgen⟩ := hs
        have onet := process_network ho
        simp only [pure, Except.pure, Except.ok.injEq] at him
        split at him
        · rename_i hacc'
          simp only [Option.some.injEq] at him
          subst him
          refine ⟨by rw [← hacc]; exact hacc', ?_, ?_, ?_, ?_, ?_, hbgp⟩
          · intro z hz
            rw [hcomm]
            exact contains_after (orig := x) (L := L) hP (by simp [Route.communities, hb]) z hz
          · rw [hpath]; simp [Route.asPath, hb]
          · rw [onet]
          · intro ip hip; rw [hnh']; simp_all
          · rw [hgen]
        · simp at him

end FatTree.Exits.K4
