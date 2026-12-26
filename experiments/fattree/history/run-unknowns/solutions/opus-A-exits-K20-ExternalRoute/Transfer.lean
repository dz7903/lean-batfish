import LeanBatfishLib
import experiments.fattree.runs.trial.PolicyMain
import experiments.fattree.runs.trial.Comms
import experiments.fattree.runs.trial.Checks

/-!
# Good routes across a link

A *good* route for the prefix at a router of tier `τ`, for the tenants `S`: it carries the
communities `tracked τ S` says, it is a BGP route, and its AS path has only AS numbers
`asOk τ` allows.
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

set_option maxHeartbeats 1000000

structure Good (τ : Nat) (S : List Nat) (r : Route) : Prop where
  comm : ∀ x b, (tracked τ S).lookup x = some b → r.communities.contains x = b
  bs : r.bgp.isSome = true
  gen : r.generated = false
  proto : r.protocol = .bgp
  nr : r.nonRouting = false
  ap : ∀ s ∈ r.asPath, ∀ a ∈ s.asns, asOk τ a = true

theorem asOk_mono {τ τ' a : Nat} (h : τ' ≤ τ) (ha : asOk τ a = true) : asOk τ' a = true := by
  simp only [asOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases ha with (h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr ⟨by omega, h3⟩)
  · exact Or.inr ⟨by omega, h5⟩

/-- What a session needs for the proof. -/
def sessionOk (s : Bgp.Session) : Bool :=
  s.isEbgp && s.localEnd.af.capabilities.sendCommunity &&
  s.localEnd.af.capabilities.allowRemoteAsOut == .always

theorem contains_postExport_comms (s : Bgp.Session) (hs : sessionOk s = true) (cs : CommunitySet)
    (x : Community) (hx : x.isStandard = true) :
    (let caps := s.localEnd.af.capabilities
     let comms := if !caps.sendCommunity then
          if caps.sendExtendedCommunity then cs.filter Community.isExtended else {}
        else if !caps.sendExtendedCommunity then cs.filter Community.isStandard
        else cs
     if s.isEbgp then Bgp.dropNonTransitive comms else comms).contains x = cs.contains x := by
  simp only [sessionOk, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨he, hc⟩, _⟩ := hs
  simp only [he, hc, Bool.not_true, Bool.false_eq_true, if_false, if_true, Bgp.dropNonTransitive]
  have ht : x.isTransitive = true := by cases x <;> simp_all [Community.isStandard, Community.isTransitive]
  split <;> simp [contains_filter, hx, ht]

theorem lookup_noAdvertise (τ : Nat) (S : List Nat) :
    (tracked τ S).lookup Bgp.noAdvertise = some false := rfl
theorem lookup_noExport (τ : Nat) (S : List Nat) :
    (tracked τ S).lookup Bgp.noExport = some false := rfl
theorem lookup_externalTag (τ : Nat) (S : List Nat) :
    (tracked τ S).lookup externalTag = some true := rfl
theorem lookup_tenant (τ : Nat) (S : List Nat) (t : Nat) (h1 : 1 ≤ t) (h2 : t ≤ 8) :
    (tracked τ S).lookup (tenantTag t) = some (S.contains t) := by
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mem_of_lookup {l : List (Community × Bool)} {x : Community} {b : Bool}
    (h : l.lookup x = some b) : ∃ y ∈ l, y.1 = x := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq; exact ⟨a, by simp, (beq_iff_eq.1 heq).symm⟩
    · obtain ⟨y, hy, e⟩ := ih h; exact ⟨y, by simp [hy], e⟩

theorem tracked_keys (τ : Nat) (S : List Nat) : ∀ y ∈ tracked τ S, y.1.isStandard = true := by
  simp [tracked, tenants, tenantTag, externalTag, downTag, Bgp.noAdvertise, Bgp.noExport,
    Community.isStandard]

theorem tracked_standard {τ : Nat} {S : List Nat} {x : Community} {b : Bool}
    (h : (tracked τ S).lookup x = some b) : x.isStandard = true := by
  obtain ⟨y, hy, rfl⟩ := mem_of_lookup h
  exact tracked_keys τ S y hy

/-- Pre-export of a good route. -/
theorem preExport_good {τ : Nat} {S : List Nat} {s : Bgp.Session} (hs : sessionOk s = true)
    {x : Route} (hx : Good τ S x) :
    ∃ pre, Bgp.preExport s x = some pre ∧ pre.communities = x.communities ∧
      pre.asPath = x.asPath ∧ pre.nextHop = .discard ∧ pre.nonRouting = false ∧
      pre.generated = x.generated ∧ pre.bgp.isSome = true ∧ pre.network = x.network ∧
      pre.protocol = .bgp := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.1 hx.bs
  have hna := hx.comm _ _ (lookup_noAdvertise τ S)
  have hne := hx.comm _ _ (lookup_noExport τ S)
  simp only [Route.communities, hattrs, Option.map_some, Option.getD_some] at hna hne
  simp only [sessionOk, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨he, _⟩, hmode⟩ := hs
  simp only [Bgp.preExport, hattrs, hna, hne, he, hmode, hx.proto, Bgp.allowAsPathOut]
  simp [Bgp.preExport.reflectedClusterList, guard, Route.communities, Route.asPath, hattrs,
    hx.proto, hna, hne]

/-- A route as it leaves over a session, from the policy's output `o`. -/
structure Sent (s : Bgp.Session) (x : Route) (w : W) (y : Route) : Prop where
  ap : y.asPath = #[AsSet.single s.localAs] ++ x.asPath
  nh : y.nextHop = .ip s.localIp
  net : y.network = x.network
  cm : ∀ c, c.isStandard = true → y.communities.contains c = (commsW x x w).contains c
  proto : y.protocol = .bgp
  nr : y.nonRouting = false
  gen : y.generated = false
  bs : y.bgp.isSome = true

theorem export_abs {τ : Nat} {S : List Nat} {c : Configuration} {s : Bgp.Session}
    (hs : sessionOk s = true) (huo : useOutputAttributesFor c = false) {pe : RoutingPolicy}
    (hpe : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pe) {outs : Outs}
    (hab : aCallPolicy c (envOf (tracked τ S) (fun _ => none)) policyFuel pe none = some outs)
    {x : Route} (hx : Good τ S x) :
    ∃ w r y, (w, r) ∈ outs ∧
      Bgp.exportRoute c s x = .ok (if r.value then some y else none) ∧ Sent s x w y := by
  obtain ⟨pre, hpre, hpc, hpa, hpn, hpnr, hpg, hpb, hpnet, hpp⟩ := preExport_good hs hx
  have hctx : Ctx c (envOf (tracked τ S) (fun _ => none)) (Bgp.policyContext c s .out x) :=
    ⟨rfl, huo, rfl, fun x' b h => hx.comm x' b h, fun _ _ _ h => by cases h⟩
  obtain ⟨w, r, o, hw, hproc, hok⟩ := process_abs hctx pe pre hpb hab
  have hcm : commsW x pre w = commsW x x w := by cases w <;> simp [commsW, hpc]
  refine ⟨w, r, Bgp.postExport s x.nextHopIp? o, hw, ?_, ?_⟩
  · simp only [Bgp.exportRoute, hpre, hpe, Bgp.policyContext] at hproc ⊢
    rw [hproc]
    cases r.value <;> rfl
  · have hok : OutOk x pre w o := hok
    have hs' := hs
    simp only [sessionOk, Bool.and_eq_true, beq_iff_eq] at hs'
    obtain ⟨⟨he, _⟩, _⟩ := hs'
    obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.1 hok.bs
    have hnh : o.nextHopIp? = none := by simp [Route.nextHopIp?, hok.nh, hpn]
    have hap := hok.ap
    have hcm' := hok.cm
    simp only [Route.asPath, Route.communities, hattrs, Option.map_some, Option.getD_some] at hap hcm'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (Option.map (fun x => x.asPath) pre.bgp).getD #[] =
          (Option.map (fun x => x.asPath) x.bgp).getD #[] := hpa
      simp [Bgp.postExport, Route.asPath, hattrs, he, hap, this]
    · simp [Bgp.postExport, hnh, he]
    · simp [Bgp.postExport, hok.net, hpnet]
    · intro c hc
      have := contains_postExport_comms s hs attrs.communities c hc
      simp only [Bgp.postExport, Route.communities, hattrs, Option.map_some, Option.getD_some,
        Option.getD] at this ⊢
      rw [this, hcm', hcm]
    · simp [Bgp.postExport, hok.proto, hpp]
    · simp [Bgp.postExport, hok.nr, hpnr]
    · simp [Bgp.postExport, hok.gen, hpg, hx.gen]
    · simp [Bgp.postExport]

/-- A route as a router takes it in, after its import policy's outcome `w`. -/
structure Recv (y : Route) (w : W) (ip : Ip) (z : Route) : Prop where
  ap : z.asPath = y.asPath
  nh : z.nextHop = .ip ip
  net : z.network = y.network
  cm : z.communities = commsW y y w
  proto : z.protocol = .bgp
  nr : z.nonRouting = y.nonRouting
  gen : z.generated = y.generated
  bs : z.bgp.isSome = true

theorem import_none {c : Configuration} {s : Bgp.Session} (hs : s.isEbgp = true)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none)
    {y : Route} (hb : y.bgp.isSome = true) {ip : Ip} (hnh : y.nextHopIp? = some ip) :
    ∃ z, Bgp.importRoute c s y = .ok (if Bgp.AsPath.containsAs y.asPath s.localAs then none else some z) ∧
      Recv y none ip z := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.1 hb
  let b : Route := { y with
      admin := Bgp.adminCost s.localEnd.process .bgp, nextHop := .ip ip,
      protocol := .bgp
      bgp := some { attrs with
        receivedFrom := .ip s.remoteIp, srcProtocol := some .bgp,
        originMechanism := .learned
        receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }
  refine ⟨b, ?_, ?_⟩
  · simp only [Bgp.importRoute, hattrs, hnh, hpol, Route.asPath, Option.map_some, Option.getD_some]
    split
    · rfl
    · rfl
  · exact ⟨by simp [Route.asPath, hattrs, b], rfl, rfl, by simp [Route.communities, hattrs, b, commsW],
      rfl, rfl, rfl, rfl⟩

theorem import_some {c : Configuration} {s : Bgp.Session} (hs : s.isEbgp = true)
    (huo : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    {k : AEnv} {outs : Outs} (hab : aCallPolicy c k policyFuel pol none = some outs)
    {y : Route} (hy : AgreeC k y.communities)
    (hpfx : ∀ n b l, k.pfx n = some b → c.routeFilterLists.find? n = some l →
      l.permits y.network = b)
    (hb : y.bgp.isSome = true) {ip : Ip} (hnh : y.nextHopIp? = some ip) :
    ∃ w r z, (w, r) ∈ outs ∧ Bgp.importRoute c s y =
      .ok (if Bgp.AsPath.containsAs y.asPath s.localAs then none else if r.value then some z else none) ∧
      Recv y w ip z := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.1 hb
  let b : Route := { y with
      admin := Bgp.adminCost s.localEnd.process .bgp, nextHop := .ip ip,
      protocol := .bgp
      bgp := some { attrs with
        receivedFrom := .ip s.remoteIp, srcProtocol := some .bgp,
        originMechanism := .learned
        receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }
  have hctx : Ctx c k (Bgp.policyContext c s .in y) := ⟨rfl, huo, rfl, hy, hpfx⟩
  obtain ⟨w, r, o, hw, hproc, hok⟩ := process_abs hctx pol b rfl hab
  have hok : OutOk y b w o := hok
  refine ⟨w, r, o, hw, ?_, ?_⟩
  · simp only [Bgp.importRoute, hattrs, hnh, hpol, Route.asPath, Option.map_some, Option.getD_some]
    split
    · rfl
    · rw [hproc]
      rfl
  · have hcm : commsW y b w = commsW y y w := by
      cases w <;> simp [commsW, b, Route.communities, hattrs]
    exact ⟨by rw [hok.ap]; simp [b, Route.asPath, hattrs], by rw [hok.nh],
      by rw [hok.net], by rw [hok.cm, hcm], by rw [hok.proto],
      by rw [hok.nr], by rw [hok.gen], hok.bs⟩

/-! ## Prefix lists within the fabric -/

theorem and_of_or_not (a b m : UInt32) (h : (a ||| ~~~m) = (b ||| ~~~m)) : (a &&& m) = (b &&& m) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at e
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
    cases hm : m.toBitVec.getLsbD i <;> simp_all

theorem and_netmask_idem (x : UInt32) (m : UInt32) : (x &&& m) &&& m = x &&& m := by
  rw [UInt32.and_assoc, UInt32.and_self]

theorem fabric_permits_false {l : RouteFilterList} (hl : fabricSafe l = true) {p : Prefix}
    (hp : External p) : l.permits p = false := by
  cases h : l.permits p with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r, hr, hmem⟩ := RouteFilterList.permits_bound h
    simp only [RouteFilterList.permitRanges, List.mem_map, List.mem_filter] at hr
    obtain ⟨line, ⟨hline, hperm⟩, rfl⟩ := hr
    have hsafe := (Array.all_eq_true'.1 hl) line (by simpa using hline)
    simp only [beq_iff_eq] at hperm
    simp only [hperm, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hsafe
    obtain ⟨q, hq, ⟨hm, hip⟩, hlen⟩ := hsafe
    simp only [NetRange.mem, IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hmem
    obtain ⟨hw, hlo, _⟩ := hmem
    have h1 := UInt32.or_mask_subset _ _ _ _ _ hw hm hip
    have h2 := and_of_or_not _ _ _ h1
    have hqm : q.addr.bits &&& netmask q.len = q.addr.bits := by
      simp only [fabricBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact and_netmask_idem _ _
    have hc : q.containsPrefix p = true := by
      simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      refine ⟨?_, ?_⟩
      · show q.len.val ≤ p.len.val; omega
      · rw [h2, hqm]
    rw [hp q hq] at hc
    cases hc

/-! ## Across a link -/

theorem lookup_mem {l : List (Community × Bool)} {x : Community} {b : Bool}
    (h : l.lookup x = some b) : (x, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      cases h
      have : a.1 = x := (beq_iff_eq.1 heq).symm
      exact List.mem_cons.2 (Or.inl (by rw [← this]))
    · exact List.mem_cons_of_mem _ (ih h)

/-- The known value of a community after a policy outcome `w`. -/
def knownAfter (k : AEnv) (w : W) (x : Community) : Option Bool :=
  match w with
  | some lit => if lit.contains x then some true else k.comm x
  | none => k.comm x

theorem contains_commsW {k : AEnv} {y : Route} (hy : AgreeC k y.communities) (w : W)
    {x : Community} {b : Bool} (h : knownAfter k w x = some b) :
    (commsW y y w).contains x = b := by
  cases w with
  | none => exact hy x b h
  | some lit =>
    simp only [knownAfter] at h
    simp only [commsW, contains_unionLit]
    split at h
    · cases h; rename_i hl; have : x ∈ lit := by simpa using hl
      simp [this]
    · rename_i hl; have : x ∉ lit := by simpa using hl
      simp [hy x b h, this]

theorem agree_afterExport {k : AEnv} {x : Route} (hx : AgreeC k x.communities) {s : Bgp.Session}
    {w : W} {y : Route} (hy : Sent s x w y) : AgreeC (afterExport k w) y.communities := by
  intro c b h
  simp only [afterExport] at h
  split at h
  · rename_i hc
    rw [hy.cm c hc]
    exact contains_commsW hx w h
  · cases h

theorem good_of_finalOk {τ : Nat} {S : List Nat} {k : AEnv} {y : Route}
    (hy : AgreeC k y.communities) {w : W} (hf : finalOk k w (tracked τ S) = true) {z : Route}
    (hz : z.communities = commsW y y w) :
    ∀ x b, (tracked τ S).lookup x = some b → z.communities.contains x = b := by
  intro x b hl
  have := (List.all_eq_true.1 hf) (x, b) (lookup_mem hl)
  simp only [beq_iff_eq] at this
  rw [hz]
  exact contains_commsW hy w this

/-- The facts a link needs, besides the policy check. -/
def linkFacts (k i : Router) (s : Bgp.Session) : Bool :=
  sessionOk s.reverse && s.isEbgp && !useOutputAttributesFor k.config &&
  !useOutputAttributesFor i.config

theorem agree_good {τ : Nat} {S : List Nat} {x : Route} (hx : Good τ S x) :
    AgreeC (envOf (tracked τ S) (fun _ => none)) x.communities := fun c b h => hx.comm c b h

/-- **Good routes stay good across a link.** -/
theorem link_good {k i : Router} {s : Bgp.Session} {S : List Nat}
    (hl : linkCheck k i s S false = true) (hf : linkFacts k i s = true)
    {x : Route} (hx : Good (tierOf k) S x) {y : Route}
    (hy : Bgp.exportRoute k.config s.reverse x = .ok (some y)) {z : Route}
    (hz : Bgp.importRoute i.config s y = .ok (some z)) : Good (tierOf i) S z := by
  simp only [linkFacts, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨hso, heb⟩, huk⟩, hui⟩ := hf
  unfold linkCheck at hl
  simp only [policyOf, Option.bind_some] at hl
  split at hl
  · cases hl
  rename_i pe hpe
  split at hl
  · cases hl
  rename_i outs hab
  obtain ⟨w, r, y', hw, hexp, hsent⟩ := export_abs hso huk hpe hab hx
  rw [hexp] at hy
  have hrv : r.value = true := by cases h : r.value <;> simp_all
  simp only [hrv, if_true, Except.ok.injEq, Option.some.injEq] at hy
  subst hy
  have hall := (List.all_eq_true.1 hl) (w, r) hw
  simp only [hrv, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨himp, has⟩, hτ⟩, _⟩ := hall
  have hag := agree_afterExport (agree_good hx) hsent
  have hnh : y'.nextHopIp? = some s.reverse.localIp := by simp [Route.nextHopIp?, hsent.nh]
  -- the AS path
  have hap : ∀ a ∈ z.asPath, ∀ n ∈ a.asns, asOk (tierOf i) n = true → True := fun _ _ _ _ _ => trivial
  clear hap
  have hpath : ∀ (zz : Route), zz.asPath = y'.asPath →
      ∀ a ∈ zz.asPath, ∀ n ∈ a.asns, asOk (tierOf i) n = true := by
    intro zz hzz a ha n hn
    rw [hzz, hsent.ap] at ha
    rcases Array.mem_append.1 ha with ha | ha
    · simp only [Array.mem_singleton] at ha
      subst ha
      simp only [AsSet.single, Array.mem_singleton] at hn
      subst hn
      exact has
    · exact asOk_mono hτ (hx.ap a ha n hn)
  unfold importCheck at himp
  simp only [policyOf] at himp
  split at himp
  · rename_i hnone
    obtain ⟨z', hz', hrecv⟩ := import_none heb hnone hsent.bs hnh
    rw [hz'] at hz
    split at hz
    · cases hz
    simp only [Except.ok.injEq, Option.some.injEq] at hz
    subst hz
    exact ⟨good_of_finalOk hag himp hrecv.cm, hrecv.bs, by rw [hrecv.gen, hsent.gen],
      hrecv.proto, by rw [hrecv.nr, hsent.nr], hpath _ hrecv.ap⟩
  · rename_i pol hpol
    split at himp
    · cases himp
    rename_i outs2 hab2
    obtain ⟨w2, r2, z', hw2, hz', hrecv⟩ :=
      import_some heb hui hpol hab2 hag (fun _ _ _ h => by cases h) hsent.bs hnh
    rw [hz'] at hz
    have hall2 := (List.all_eq_true.1 himp) (w2, r2) hw2
    split at hz
    · cases hz
    have hrv2 : r2.value = true := by cases h : r2.value <;> simp_all
    simp only [hrv2, if_true, Except.ok.injEq, Option.some.injEq] at hz
    subst hz
    simp only [hrv2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall2
    exact ⟨good_of_finalOk hag hall2.1 hrecv.cm, hrecv.bs, by rw [hrecv.gen, hsent.gen],
      hrecv.proto, by rw [hrecv.nr, hsent.nr], hpath _ hrecv.ap⟩

/-- The receiving AS is not on the path of a good route sent over the link. -/
def loopFree (k : Router) (s : Bgp.Session) : Bool :=
  !asOk (tierOf k) s.localAs && s.localAs != s.remoteAs

theorem not_containsAs {τ : Nat} {path : AsPath} (hp : ∀ a ∈ path, ∀ n ∈ a.asns, asOk τ n = true)
    {asn : Nat} (h : asOk τ asn = false) : Bgp.AsPath.containsAs path asn = false := by
  unfold Bgp.AsPath.containsAs
  rw [Bool.eq_false_iff]
  intro hc
  obtain ⟨a, ha, hc⟩ := Array.any_eq_true'.1 hc
  simp only [Bgp.AsSet.contains, Array.contains_iff_mem] at hc
  rw [hp a ha asn hc] at h
  cases h

/-- **Over an open link, a good route always gets through.** -/
theorem link_accept {k i : Router} {s : Bgp.Session} {S : List Nat}
    (hl : linkCheck k i s S true = true) (hf : linkFacts k i s = true)
    (hloop : loopFree k s = true) {x : Route} (hx : Good (tierOf k) S x) :
    ∃ y z, Bgp.exportRoute k.config s.reverse x = .ok (some y) ∧
      Bgp.importRoute i.config s y = .ok (some z) ∧ z.network = x.network ∧
      z.nextHop = .ip s.remoteIp := by
  simp only [linkFacts, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨hso, heb⟩, huk⟩, hui⟩ := hf
  simp only [loopFree, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hloop
  obtain ⟨hlo1, hlo2⟩ := hloop
  unfold linkCheck at hl
  simp only [policyOf, Option.bind_some] at hl
  split at hl
  · cases hl
  rename_i pe hpe
  split at hl
  · cases hl
  rename_i outs hab
  obtain ⟨w, r, y', hw, hexp, hsent⟩ := export_abs hso huk hpe hab hx
  have hall := (List.all_eq_true.1 hl) (w, r) hw
  have hrv : r.value = true := by
    cases h : r.value
    · simp [h] at hall
    · rfl
  rw [hrv] at hexp
  simp only [hrv, Bool.not_true, Bool.false_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.true_or] at hall
  obtain ⟨⟨himp, _⟩, _⟩ := hall
  have hag := agree_afterExport (agree_good hx) hsent
  have hnh : y'.nextHopIp? = some s.reverse.localIp := by simp [Route.nextHopIp?, hsent.nh]
  have hnc : Bgp.AsPath.containsAs y'.asPath s.localAs = false := by
    rw [hsent.ap]
    unfold Bgp.AsPath.containsAs
    rw [Array.any_append]
    simp only [Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · simp [AsSet.single, Bgp.AsSet.contains, Bgp.Session.reverse]
      first | exact fun h => hlo2 h.symm | exact fun h => hlo2 h
    · have := not_containsAs hx.ap hlo1
      unfold Bgp.AsPath.containsAs at this
      exact this
  unfold importCheck at himp
  simp only [policyOf] at himp
  split at himp
  · rename_i hnone
    obtain ⟨z', hz', hrecv⟩ := import_none heb hnone hsent.bs hnh
    refine ⟨y', z', hexp, ?_, by rw [hrecv.net, hsent.net], hrecv.nh⟩
    rw [hz', hnc]; rfl
  · rename_i pol hpol
    split at himp
    · cases himp
    rename_i outs2 hab2
    obtain ⟨w2, r2, z', hw2, hz', hrecv⟩ :=
      import_some heb hui hpol hab2 hag (fun _ _ _ h => by cases h) hsent.bs hnh
    have hall2 := (List.all_eq_true.1 himp) (w2, r2) hw2
    have hrv2 : r2.value = true := by
      cases h : r2.value
      · simp [h] at hall2
      · rfl
    refine ⟨y', z', hexp, ?_, by rw [hrecv.net, hsent.net], hrecv.nh⟩
    rw [hz', hnc, hrv2]; rfl

/-! ## From the WAN -/

def wanCheck (c : Configuration) (s : Bgp.Session) (S : List Nat) (accept : Bool) : Bool :=
  importCheck c (policyOf c s.localEnd.af.importPolicy) (envOf (trackedWan S) (pfxEnv c))
    (tracked 2 S) accept

theorem agree_wan {S : List Nat} {r : Route} (hin : InOrder S r) (c : Configuration) :
    AgreeC (envOf (trackedWan S) (pfxEnv c)) r.communities := by
  intro x b h
  have hm := lookup_mem h
  obtain ⟨hten, hd, he, hne, hna, _⟩ := hin
  have ht : ∀ t, 1 ≤ t → t ≤ 8 → r.communities.contains (tenantTag t) = S.contains t := by
    intro t h1 h2
    have := hten t h1 h2
    simp only [communitiesOf, Route.communities] at this ⊢
    rw [Bool.eq_iff_iff, List.contains_iff_mem]; exact this
  simp only [communitiesOf] at hd he hne hna
  simp only [trackedWan, tenants, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ht _ (by decide) (by decide)
    | exact hd | exact he | exact hne | exact hna

theorem pfx_wan {c : Configuration} {p : Prefix} (hp : External p) :
    ∀ n b l, (envOf (trackedWan S) (pfxEnv c)).pfx n = some b →
      c.routeFilterLists.find? n = some l → l.permits p = b := by
  intro n b l h hl
  simp only [envOf, pfxEnv, hl] at h
  split at h
  · cases h; exact fabric_permits_false (by assumption) hp
  · cases h

theorem announcement_facts {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin) :
    a.2.bgp.isSome = true ∧ a.2.nextHopIp? = some a.1 ∧ a.2.nonRouting = false ∧
      a.2.generated = false := by
  obtain ⟨_, _, _, _, _, h⟩ := ha
  rw [h]; simp [announcement, Route.nextHopIp?]

/-- **What a core takes from the WAN is good.** -/
theorem wan_good {c : Configuration} {s : Bgp.Session} {S : List Nat}
    (hw : wanCheck c s S false = true) (heb : s.isEbgp = true)
    (huo : useOutputAttributesFor c = false) {p : Prefix} (hp : External p) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hnet : a.2.network = p) (hin : InOrder S a.2) {z : Route}
    (hz : Bgp.importRoute c s a.2 = .ok (some z)) : Good 2 S z := by
  obtain ⟨hb, hnh, hnr, hgen⟩ := announcement_facts ha
  have hag := agree_wan hin c
  have hpath : ∀ (zz : Route), zz.asPath = a.2.asPath →
      ∀ x ∈ zz.asPath, ∀ n ∈ x.asns, asOk 2 n = true := by
    intro zz hzz x hx n hn
    rw [hzz] at hx
    have := hin.2.2.2.2.2 x hx n hn
    simp [asOk, this]
  unfold wanCheck importCheck at hw
  simp only [policyOf] at hw
  split at hw
  · rename_i hnone
    obtain ⟨z', hz', hrecv⟩ := import_none heb hnone hb hnh
    rw [hz'] at hz
    split at hz
    · cases hz
    simp only [Except.ok.injEq, Option.some.injEq] at hz
    subst hz
    exact ⟨good_of_finalOk hag hw hrecv.cm, hrecv.bs, by rw [hrecv.gen, hgen],
      hrecv.proto, by rw [hrecv.nr, hnr], hpath _ hrecv.ap⟩
  · rename_i pol hpol
    split at hw
    · cases hw
    rename_i outs2 hab2
    obtain ⟨w2, r2, z', hw2, hz', hrecv⟩ :=
      import_some heb huo hpol hab2 hag (by rw [hnet]; exact pfx_wan hp) hb hnh
    rw [hz'] at hz
    have hall2 := (List.all_eq_true.1 hw) (w2, r2) hw2
    split at hz
    · cases hz
    have hrv2 : r2.value = true := by cases h : r2.value <;> simp_all
    simp only [hrv2, if_true, Except.ok.injEq, Option.some.injEq] at hz
    subst hz
    simp only [hrv2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall2
    exact ⟨good_of_finalOk hag hall2.1 hrecv.cm, hrecv.bs, by rw [hrecv.gen, hgen],
      hrecv.proto, by rw [hrecv.nr, hnr], hpath _ hrecv.ap⟩

/-- **A core takes what the WAN announces.** -/
theorem wan_accept {c : Configuration} {s : Bgp.Session} {S : List Nat}
    (hw : wanCheck c s S true = true) (heb : s.isEbgp = true)
    (huo : useOutputAttributesFor c = false) (hlocal : asOk 2 s.localAs = false)
    {p : Prefix} (hp : External p) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hnet : a.2.network = p) (hin : InOrder S a.2) :
    ∃ z, Bgp.importRoute c s a.2 = .ok (some z) ∧ z.network = p ∧ z.nextHop = .ip a.1 := by
  obtain ⟨hb, hnh, hnr, hgen⟩ := announcement_facts ha
  have hag := agree_wan hin c
  have hnc : Bgp.AsPath.containsAs a.2.asPath s.localAs = false := by
    refine not_containsAs (τ := 2) ?_ hlocal
    intro x hx n hn
    have := hin.2.2.2.2.2 x hx n hn
    simp [asOk, this]
  unfold wanCheck importCheck at hw
  simp only [policyOf] at hw
  split at hw
  · rename_i hnone
    obtain ⟨z', hz', hrecv⟩ := import_none heb hnone hb hnh
    refine ⟨z', ?_, by rw [hrecv.net, hnet], hrecv.nh⟩
    rw [hz', hnc]; rfl
  · rename_i pol hpol
    split at hw
    · cases hw
    rename_i outs2 hab2
    obtain ⟨w2, r2, z', hw2, hz', hrecv⟩ :=
      import_some heb huo hpol hab2 hag (by rw [hnet]; exact pfx_wan hp) hb hnh
    have hall2 := (List.all_eq_true.1 hw) (w2, r2) hw2
    have hrv2 : r2.value = true := by
      cases h : r2.value
      · simp [h] at hall2
      · rfl
    refine ⟨z', ?_, by rw [hrecv.net, hnet], hrecv.nh⟩
    rw [hz', hnc, hrv2]; rfl

end FatTree.Proof
