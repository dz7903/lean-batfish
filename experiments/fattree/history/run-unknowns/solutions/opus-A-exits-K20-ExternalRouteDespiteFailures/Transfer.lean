import experiments.fattree.runs.trial.PolicySound
import experiments.fattree.runs.trial.QSort

/-!
# Routes over a BGP session, from the model of route maps

`process_model`: a policy the model evaluates runs as the model says. `export_model` and
`import_model`: a route's export over a session and its import, when the model evaluates the
session's policies, in terms of the model's outcome. `KBits r bits`: the communities of `kSet`
that route `r` carries are those of `bits`; `applyBits` follows them through the policies'
writes.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Policy LeanBatfish.Model FatTree

theorem process_model {m : MCtx} {ctx : Context} (hA : Agree m ctx) {pol : RoutingPolicy}
    {r : Result} {e : EffD} (h : mCall m policyFuel pol = some (r, e)) (out : Route) :
    Policy.process ctx pol out = .ok ⟨r.value, e.apply ctx.original.communities out⟩ := by
  have hd : Det (callPolicy policyFuel pol) ctx r e := by
    rw [show policyFuel = 255 + 1 from rfl, callPolicy_eq]
    exact det_callL (model_sound hA 255).1 _ _ _ h
  have := hd { output := out } ⟨rfl, rfl, rfl, rfl⟩
  unfold Policy.process
  show (callPolicy policyFuel pol ctx { output := out } >>= _) = _
  rw [this]
  simp [bind, Except.bind, pure, Except.pure]

/-- The communities of `kSet` that `r` carries are those of `bits`. -/
def KBits (r : Route) (bits : List Community) : Prop :=
  ∀ c ∈ kSet, r.communities.contains c = bits.contains c

def applyBits (e : EffD) (bits : List Community) : List Community :=
  match e.lit with
  | some L => bits ++ kSet.filter (fun c => L.contains c)
  | none => bits

theorem communities_apply (C : CommunitySet) (e : EffD) (o : Route) (b : BgpAttrs)
    (ho : o.bgp = some b) :
    (e.apply C o).communities = match e.lit with
      | some L => CommunitySet.ofArray ((#[] ++ C.toArray) ++ L.toArray)
      | none => b.communities := by
  obtain ⟨lp, mt, lit⟩ := e
  cases lit <;> simp [EffD.apply, Route.communities, ho]

theorem kbits_apply {C : CommunitySet} {bits : List Community}
    (hC : ∀ c ∈ kSet, C.contains c = bits.contains c) (e : EffD) {o : Route} {b : BgpAttrs}
    (ho : o.bgp = some b) (hb : b.communities = C) :
    KBits (e.apply C o) (applyBits e bits) := by
  intro c hc
  rw [communities_apply C e o b ho]
  unfold applyBits
  cases hl : e.lit with
  | none => simp only; rw [hb]; exact hC c hc
  | some L =>
    simp only
    apply Bool.eq_iff_iff.mpr
    rw [CommunitySet.contains_ofArray]
    simp only [Array.mem_append, Array.empty_append, List.contains_append, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_filter]
    have h1 := hC c hc
    constructor
    · rintro (h | h)
      · left
        have : C.contains c = true := by
          simp [CommunitySet.contains, Array.contains_iff_mem, h]
        rw [h1] at this
        exact List.contains_iff_mem.mp this
      · right
        exact ⟨hc, by simp [CommunitySet.contains, Array.contains_iff_mem, h]⟩
    · rintro (h | ⟨_, h⟩)
      · left
        have : bits.contains c = true := List.contains_iff_mem.mpr h
        rw [← h1] at this
        simpa [CommunitySet.contains, Array.contains_iff_mem] using this
      · right
        simpa [CommunitySet.contains, Array.contains_iff_mem] using h

/-! ## Export -/

theorem preExport_spec {s : Bgp.Session} {r pre : Route} {attrs : BgpAttrs}
    (hr : r.bgp = some attrs) (h : Bgp.preExport s r = some pre) :
    pre.network = r.network ∧ pre.generated = r.generated ∧ pre.nextHop = .discard ∧
    pre.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ pre.nonRouting = false ∧
    ∃ b, pre.bgp = some b ∧ b.communities = attrs.communities ∧ b.asPath = attrs.asPath := by
  unfold Bgp.preExport at h
  simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
  simp only [bind, Option.bind] at h
  repeat' split at h
  all_goals first
    | cases h
    | (simp only [Option.some.injEq] at h
       subst h
       exact ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩)
    | skip
  all_goals simp_all

theorem preExport_some {s : Bgp.Session} {r : Route} {attrs : BgpAttrs}
    (hr : r.bgp = some attrs) (heb : s.isEbgp = true)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false)
    (hal : Bgp.allowAsPathOut attrs.asPath s.remoteAs
      s.localEnd.af.capabilities.allowRemoteAsOut = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom) :
    ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hr, heb, hna, hne, hal, hmode, guard, failure, Option.bind]

/-- The policy context is that of a route map read on the original route (Cisco). -/
def CiscoFormat (c : Configuration) : Prop := useOutputAttributesFor c = false

theorem agree_policyContext {m : MCtx} {c : Configuration} {s : Bgp.Session} {dir : Direction}
    {r : Route} (hc : m.config = c) (hf : CiscoFormat c) (hb : KBits r m.bits)
    (hp : ∀ name l, c.routeFilterLists.find? name = some l → l.permits r.network = m.pfx) :
    Agree m (Bgp.policyContext c s dir r) :=
  ⟨hc.symm, hf, rfl, hb, fun name l h => hp name l (hc ▸ h)⟩

theorem exportRoute_model {m : MCtx} {c : Configuration} {s : Bgp.Session} {r pre : Route}
    (hpre : Bgp.preExport s r = some pre) {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hA : Agree m (Bgp.policyContext c s .out r)) {res : Result} {e : EffD}
    (hm : mCall m policyFuel pol = some (res, e)) :
    Bgp.exportRoute c s r = .ok (if res.value then
      some (Bgp.postExport s r.nextHopIp? (e.apply r.communities pre)) else none) := by
  unfold Bgp.exportRoute
  simp only [hpre, hpol]
  rw [process_model hA hm]
  simp only [Bgp.policyContext]
  cases res.value <;> rfl

theorem filter_contains (s : CommunitySet) (f : Community → Bool) (c : Community) :
    (s.filter f).contains c = (s.contains c && f c) := by
  simp only [CommunitySet.filter, CommunitySet.contains]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem, Array.mem_filter, Bool.and_eq_true]

theorem kSet_std : ∀ c ∈ kSet, c.isStandard = true ∧ c.isTransitive = true := by decide

/-- What post-export gives on eBGP with communities sent. -/
theorem postExport_spec {s : Bgp.Session} {o : Route} {b : BgpAttrs} (nh : Option Ip)
    (ho : o.bgp = some b) (hnh : o.nextHop = .discard) (heb : s.isEbgp = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true) {bits : List Community}
    (hk : KBits o bits) :
    let r2 := Bgp.postExport s nh o
    r2.network = o.network ∧ r2.nextHop = .ip s.localIp ∧ r2.nonRouting = o.nonRouting ∧
    r2.protocol = (if o.protocol == .aggregate then .bgp else o.protocol) ∧
    r2.bgp.isSome ∧ r2.asPath = #[AsSet.single s.localAs] ++ b.asPath ∧ KBits r2 bits := by
  intro r2
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [r2, Bgp.postExport, Route.nextHopIp?, hnh, heb]
  · simp [r2, Bgp.postExport, heb]
  · simp [r2, Bgp.postExport]
  · simp [r2, Bgp.postExport, Route.asPath, ho, heb]
  · intro c hc
    have := hk c hc
    obtain ⟨hs, ht⟩ := kSet_std c hc
    simp only [Route.communities, ho, Option.map_some, Option.getD_some] at this
    rw [← this]
    simp only [r2, Bgp.postExport, Route.communities, Option.map_some, Option.getD_some, ho,
      Option.getD_some, hsc, heb, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      Bgp.dropNonTransitive]
    split <;> simp [filter_contains, hs, ht]

/-! ## Import -/

/-- The route `importRoute` hands to the import policy. -/
def importBase (s : Bgp.Session) (r : Route) (a : BgpAttrs) (nh : Ip) : Route :=
  let proto : RoutingProtocol := if s.isEbgp then .bgp else .ibgp
  { r with
    admin := Bgp.adminCost s.localEnd.process proto, nextHop := .ip nh, protocol := proto
    bgp := some { a with
      receivedFrom := .ip s.remoteIp, srcProtocol := some proto, originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem importRoute_model {m : MCtx} {c : Configuration} {s : Bgp.Session} {r : Route}
    {a : BgpAttrs} (hr : r.bgp = some a) (hloop : Bgp.AsPath.containsAs a.asPath s.localAs = false)
    {nh : Ip} (hnh : r.nextHopIp? = some nh) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hA : Agree m (Bgp.policyContext c s .in r)) {res : Result} {e : EffD}
    (hm : mCall m policyFuel pol = some (res, e)) :
    Bgp.importRoute c s r = .ok (if res.value then
      some (e.apply r.communities (importBase s r a nh)) else none) := by
  unfold Bgp.importRoute
  simp only [hr, hloop, hnh, hpol, Bool.false_eq_true, if_false]
  rw [process_model hA hm]
  simp only [Bgp.policyContext]
  cases res.value <;> rfl

theorem importRoute_loop {c : Configuration} {s : Bgp.Session} {r : Route}
    {a : BgpAttrs} (hr : r.bgp = some a) (hloop : Bgp.AsPath.containsAs a.asPath s.localAs = true) :
    Bgp.importRoute c s r = .ok none := by
  unfold Bgp.importRoute
  simp [hr, hloop]
  rfl

theorem importBase_spec (s : Bgp.Session) (r : Route) (a : BgpAttrs) (nh : Ip) (e : EffD)
    (C : CommunitySet) :
    let y := e.apply C (importBase s r a nh)
    y.network = r.network ∧ y.nextHop = .ip nh ∧ y.nonRouting = r.nonRouting ∧
    y.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ y.bgp.isSome ∧ y.asPath = a.asPath ∧
    y.generated = r.generated := by
  intro y
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [y, EffD.apply, importBase]
  · simp [y, EffD.apply, importBase, Route.asPath]

end FatTreeProof
