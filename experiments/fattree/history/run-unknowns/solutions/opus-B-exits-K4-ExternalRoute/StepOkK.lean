import LeanBatfishLib
import experiments.fattree.runs.trial.NoFailureK
import LeanBatfishLib.Lemmas.Routing.Transfer
import LeanBatfishLib.Lemmas.Routing.Selection
import LeanBatfish.Model.Network

/-!
# Router updates that never fail

A router's update (`Router.update`) keeps the router's old state when Batfish would fail. For
a liveness proof this matters: a router whose updates fail never changes. `step_okK` proves
that a router's update succeeds, whatever the states it reads, from a check computed on the
network (`Network.stepCheckK`): its policies pass `Policy.callOkK`, the names it refers to are
defined, and its processes are of kinds the semantics models without failing; and from one
condition on its input: every route announced to it has a next-hop address.
-/

namespace LeanBatfish

open Std.Do Policy

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem ok_bind_invK {α β : Type} {x : EvalM α} {f : α → EvalM β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## Policies of a configuration -/

/-- Every policy of the configuration passes `callOkK` with the default policies `D`. -/
def PoliciesOkK (c : Configuration) (D : Array String) : Prop :=
  ∀ name p, c.routingPolicies.find? name = some p → callOkK c D policyFuel false p = true

def policiesOkBK (c : Configuration) (D : Array String) : Bool :=
  c.routingPolicies.all fun (_, p) => callOkK c D policyFuel false p

theorem policiesOk_ofK {c : Configuration} {D : Array String} (h : policiesOkBK c D = true) :
    PoliciesOkK c D := by
  intro name p hp
  simp only [policiesOkBK, Array.all_eq_true'] at h
  simp only [NameMap.find?, Option.map_eq_some_iff] at hp
  obtain ⟨⟨n, p'⟩, hfind, rfl⟩ := hp
  exact h _ (Array.mem_of_find?_eq_some hfind)

theorem process_named_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {name : String} {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p)
    {ctx : Context} (hctx : ctx.config = c) (out : Route) : OkK (Policy.process ctx p out) :=
  process_okK (D := D) (hctx ▸ hc name p hp)

theorem accepts_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) (r : Route) :
    OkK (Policy.accepts c p r) := by
  unfold Policy.accepts
  exact ok_bindK (process_named_okK hc hp rfl _) fun _ _ => ok_pureK _

/-! ## Moving routes -/

theorem exportRoute_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    (r : Route) : OkK (Bgp.exportRoute c s r) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact ok_pureK _
  | some pre =>
    simp only []
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      simp only []
      exact ok_bindK (process_named_okK hc hp rfl _) fun o _ => by split <;> exact ok_pureK _

/-- A route after export processing has a next-hop address. -/
theorem postExport_nextHopIpK (s : Bgp.Session) (nh : Option Ip) (r : Route) :
    (Bgp.postExport s nh r).nextHopIp?.isSome = true := by
  unfold Bgp.postExport
  cases h : r.nextHopIp? with
  | none =>
    simp only [h]
    split <;> rfl
  | some v =>
    show (match r.nextHop with
      | .ip ip => some ip
      | .iface _ ip => ip
      | .discard => none).isSome = true
    have : r.nextHopIp? = (match r.nextHop with
      | .ip ip => some ip
      | .iface _ ip => ip
      | .discard => none) := rfl
    rw [← this, h]; rfl

/-- What `Bgp.exportRoute` sends has a next-hop address. -/
theorem exportRoute_nextHopK {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.exportRoute c s r = .ok (some y)) : y.nextHopIp?.isSome = true := by
  refine Reasoning.except_result (Q := fun o => ∀ y, o = some y → y.nextHopIp?.isSome = true) ?_ h y rfl
  mvcgen [Bgp.exportRoute, Reasoning.process_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals first | exact postExport_nextHopIpK _ _ _ | simp_all

theorem fromGenerated_okK {c : Configuration} {D : Array String} {g : Route}
    {attr : Option RoutingPolicy} (hattr : ∀ pol, attr = some pol → callOkK c D policyFuel false pol = true)
    (rid : Ip) (nh : NextHop) : OkK (Bgp.fromGenerated c g attr rid nh) := by
  unfold Bgp.fromGenerated
  cases attr with
  | none => exact ok_pureK _
  | some pol =>
    simp only []
    exact ok_bindK (process_okK (D := D) (hattr pol rfl)) fun _ _ => ok_pureK _

theorem exportMainRibRoute_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    {attr : Route → Option RoutingPolicy}
    (hattr : ∀ g pol, attr g = some pol → callOkK c D policyFuel false pol = true) (r : Route) :
    OkK (Bgp.exportMainRibRoute c s r attr) := by
  have tail : ∀ b, OkK (match c.routingPolicies.find? s.localEnd.af.exportPolicy with
      | some policy => do
        let o ← Policy.process (Bgp.policyContext c s .out r) policy b
        if (!o.accepted) = true then pure none else pure (some (Bgp.postExport s none o.output))
      | _ => throw (toString "undefined BGP export policy " ++ toString s.localEnd.af.exportPolicy)) := by
    intro b
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      exact ok_bindK (process_named_okK hc hp rfl _) fun o _ => by split <;> exact ok_pureK _
  unfold Bgp.exportMainRibRoute
  dsimp only
  split
  · exact ok_bindK (fromGenerated_okK (hattr r) _ _) fun b _ => tail b
  · exact ok_bindK (ok_pureK _) fun b _ => tail b

theorem exportMainRibRoute_nextHopK {c : Configuration} {s : Bgp.Session} {r y : Route}
    {attr : Route → Option RoutingPolicy}
    (h : Bgp.exportMainRibRoute c s r attr = .ok (some y)) : y.nextHopIp?.isSome = true := by
  refine Reasoning.except_result (Q := fun o => ∀ y, o = some y → y.nextHopIp?.isSome = true) ?_ h y rfl
  mvcgen [Bgp.exportMainRibRoute, Reasoning.process_spec, Reasoning.fromGenerated_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals first | exact postExport_nextHopIpK _ _ _ | simp_all

theorem importRoute_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {s : Bgp.Session} {r : Route} (hnh : r.nextHopIp?.isSome = true) :
    OkK (Bgp.importRoute c s r) := by
  unfold Bgp.importRoute
  cases hb : r.bgp with
  | none => exact ok_pureK _
  | some attrs =>
    simp only []
    split
    · exact ok_pureK _
    · cases hn : r.nextHopIp? with
      | none => rw [hn] at hnh; cases hnh
      | some nhip =>
        simp only []
        split
        · exact ok_pureK _
        · rename_i pol hpol
          simp only [Option.bind_eq_some_iff] at hpol
          obtain ⟨name, _, hpol⟩ := hpol
          exact ok_bindK (process_named_okK hc hpol rfl _) fun _ _ => ok_pureK _

theorem redistribute_okK {c : Configuration} {D : Array String} {p : BgpProcess}
    {pol : RoutingPolicy} (hpol : callOkK c D policyFuel false pol = true) (mech : OriginMechanism)
    (r : Route) : OkK (Bgp.redistribute c p pol mech r) := by
  unfold Bgp.redistribute
  split
  · exact ok_pureK _
  · exact ok_bindK (process_okK (D := D) hpol) fun _ _ => ok_pureK _

/-- The configuration's format is one whose IS-IS distances are modeled. -/
def isisFormatOkK (c : Configuration) : Bool :=
  c.configurationFormat ∈ ["JUNIPER", "JUNIPER_SWITCH", "FLAT_JUNIPER"] ||
    c.configurationFormat ∈ ["ARISTA", "CISCO_IOS", "CISCO_IOS_XR", "CISCO_NX"]

theorem isisAdminCost_okK {c : Configuration} (h : isisFormatOkK c = true) {proto : RoutingProtocol}
    (hp : proto ∈ [.isisL1, .isisL2, .isisEl1, .isisEl2]) : OkK (Isis.adminCost c proto) := by
  simp only [isisFormatOkK, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Isis.adminCost
  rcases hp with rfl | rfl | rfl | rfl <;> simp only [] <;>
    rcases h with h | h <;> simp [h] <;> first | exact ok_pureK _ | skip
  all_goals split <;> first | exact ok_pureK _ | (split <;> first | exact ok_pureK _ | simp_all)

theorem isisAdmins_okK {c : Configuration} (h : isisFormatOkK c = true) : OkK (Isis.admins c) := by
  unfold Isis.admins
  exact ok_bindK (isisAdminCost_okK h (by simp)) fun _ _ =>
    ok_bindK (isisAdminCost_okK h (by simp)) fun _ _ =>
    ok_bindK (isisAdminCost_okK h (by simp)) fun _ _ =>
    ok_bindK (isisAdminCost_okK h (by simp)) fun _ _ => ok_pureK _

theorem isisRedistribute_okK {c : Configuration} {D : Array String} (h : isisFormatOkK c = true)
    {p : IsisProcess} {pol : RoutingPolicy} (hpol : callOkK c D policyFuel false pol = true)
    (r : Route) : OkK (Isis.redistribute c p pol r) := by
  unfold Isis.redistribute
  split
  · exact ok_pureK _
  · refine ok_bindK (isisAdminCost_okK h (by split <;> simp)) fun _ _ => ?_
    exact ok_bindK (process_okK (D := D) hpol) fun _ _ => ok_pureK _

/-! ## Totality as triples -/

theorem ok_of_tripleK {α : Type} {x : EvalM α} (h : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄) : OkK x := by
  have := h True.intro
  cases hx : x with
  | error e =>
    rw [hx] at this
    have h' : (wp⟦(throw e : Except String α)⟧ (fun _ => ⌜True⌝, ExceptConds.false)).down := this
    simp at h'
  | ok a => exact ⟨a, rfl⟩

theorem triple_of_okK {α : Type} {x : EvalM α} (h : OkK x) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by
  obtain ⟨a, rfl⟩ := h
  mvcgen

theorem process_totalK (D : Array String) (ctx : Context) (p : RoutingPolicy) (out : Route) :
    ⦃⌜callOkK ctx.config D policyFuel false p = true⌝⦄ Policy.process ctx p out ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  exact triple_of_okK (process_okK (output := out) h) True.intro

theorem accepts_totalK (D : Array String) (c : Configuration) (p : RoutingPolicy) (r : Route) :
    ⦃⌜callOkK c D policyFuel false p = true⌝⦄ Policy.accepts c p r ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  refine triple_of_okK ?_ True.intro
  unfold Policy.accepts
  exact ok_bindK (process_okK (D := D) h) fun _ _ => ok_pureK _

/-! ## Generated routes, aggregates, static routes, announcements -/

theorem activate_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {g : GeneratedRoute}
    (hdef : ∀ n, g.generationPolicy = some n → (c.routingPolicies.find? n).isSome = true)
    (cs : Array Route) : OkK (g.activate c cs) := by
  have hP := process_totalK D
  unfold GeneratedRoute.activate
  cases hg : g.generationPolicy with
  | none => exact ok_pureK _
  | some name =>
    have hd := hdef name hg
    cases hp : c.routingPolicies.find? name with
    | none => rw [hp] at hd; cases hd
    | some pol =>
      have hpol := hc name pol hp
      refine ok_of_tripleK ?_
      mvcgen [hP]
      invariants
      · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
          (onReturn := fun _ _ => ⌜True⌝) (onExcept := ExceptConds.false)
      all_goals (try simp +zetaDelta only [])
      all_goals simp_all

theorem filterM_totalK {α : Type} (xs : Array α) (f : α → EvalM Bool) :
    ⦃⌜∀ y ∈ xs, OkK (f y)⌝⦄ xs.filterM f ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  exact triple_of_okK (ok_filterMK h) True.intro

theorem callOk_of_bindK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {o : Option String} {p : RoutingPolicy} (h : o.bind c.routingPolicies.find? = some p) :
    callOkK c D policyFuel false p = true := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨name, _, h⟩ := h
  exact hc name p h

theorem aggregateRoutes_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    (p : BgpProcess) (cur : Array Route) (main : Rib) : OkK (Bgp.aggregateRoutes c p cur main) := by
  have hP := process_totalK D
  have hA := accepts_totalK D
  refine ok_of_tripleK ?_
  mvcgen [Bgp.aggregateRoutes, hP, hA]
  invariants
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  all_goals (try simp +zetaDelta only [])
  all_goals first
    | (simp_all; done)
    | exact callOk_of_bindK hc ‹_›

theorem resolveStaticNextHopIp_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    {v : Vrf} (hres : ∀ n, v.resolutionPolicy = some n → (c.routingPolicies.find? n).isSome = true)
    (rib : Rib) (ip : Ip) (recursive : Bool) :
    OkK (resolveStaticNextHopIp c v rib ip recursive) := by
  have hR : ∀ r, OkK (resolutionAllowed c v r) := by
    intro r
    unfold resolutionAllowed
    split
    · exact ok_pureK _
    · rename_i name hv
      split
      · rename_i pol hp; exact accepts_okK hc hp r
      · rename_i hp; have := hres name hv; simp_all
  refine ok_of_tripleK ?_
  mvcgen [resolveStaticNextHopIp, Rib.longestPrefixMatch, filterM_totalK]
  invariants
  · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
      (onReturn := fun _ _ => ⌜True⌝) (onExcept := ExceptConds.false)
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr ⟨_, rfl, trivial⟩
    | (simp; done)
    | (intro y _
       split
       · exact ok_pureK _
       · split
         · exact ok_pureK _
         · split
           · exact ok_pureK _
           · exact hR y)

theorem announcementRoute_okK {c : Configuration} {D : Array String} (hc : PoliciesOkK c D)
    (p : BgpProcess) (a : Announcement) : OkK (Bgp.announcementRoute c p a) := by
  have hP := process_totalK D
  refine ok_of_tripleK ?_
  mvcgen [Bgp.announcementRoute, hP]
  all_goals (try simp +zetaDelta only [])
  all_goals first
    | (simp_all; done)
    | exact callOk_of_bindK hc ‹_›

/-! ## A router's update -/

namespace Model

theorem collect_okK {α β : Type} {xs : List α} {f : α → EvalM (Array β)}
    (h : ∀ x ∈ xs, OkK (f x)) : OkK (Router.collect xs f) := by
  induction xs with
  | nil => exact ok_pureK _
  | cons x xs ih =>
    simp only [Router.collect]
    exact ok_bindK (h x (by simp)) fun _ _ =>
      ok_bindK (ih fun y hy => h y (by simp [hy])) fun _ _ => ok_pureK _

theorem ok_ret_toArrayK {β : Type} {m : EvalM (Option β)} (h : OkK m) :
    OkK (do return (← m).toArray : EvalM (Array β)) :=
  ok_bindK h fun _ _ => ok_pureK _

/-- The attribute policy of a generated route of router `k`, as exports look it up. -/
def attrPolicyOfK (k : Router) (g : Route) : Option RoutingPolicy :=
  (k.vrf.generatedRoutes.find? (·.network == g.network)).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

theorem attrPolicyOf_okK {k : Router} {D : Array String} (hc : PoliciesOkK k.config D)
    (g : Route) (pol : RoutingPolicy) (h : attrPolicyOfK k g = some pol) :
    callOkK k.config D policyFuel false pol = true := by
  simp only [attrPolicyOfK, Option.bind_eq_some_iff] at h
  obtain ⟨gr, _, n, _, h⟩ := h
  exact hc n pol h

/-- What a router needs for its exports over session `s` not to fail. -/
structure ExportsOkK (k : Router) (D : Array String) (s : Bgp.Session) : Prop where
  policies : PoliciesOkK k.config D
  exportDefined : (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true
  noAddPath : s.additionalPaths = false
  generation : ∀ g ∈ s.localEnd.peer.generatedRoutes, ∀ n, g.generationPolicy = some n →
    (k.config.routingPolicies.find? n).isSome = true

theorem exportPairs_okK {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOkK k D s)
    (ks : RouterState) : OkK (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · rename_i p _
    refine ok_bindK (collect_okK fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bindK (exportRoute_okK h.policies h.exportDefined r) fun _ _ => ok_pureK _
      · exact ok_pureK _
    · dsimp only
      split
      · exact ok_bindK (ok_pureK _) fun _ _ => ok_pureK _
      · refine ok_bindK (collect_okK fun r _ => ?_) fun _ _ => ok_pureK _
        split
        · exact ok_pureK _
        · exact ok_bindK (exportMainRibRoute_okK (attr := attrPolicyOfK k) h.policies h.exportDefined
            (attrPolicyOf_okK h.policies) r) fun _ _ => ok_pureK _
  · exact ok_pureK _

theorem exports_okK {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOkK k D s)
    (ks : RouterState) : OkK (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    refine ok_bindK (exportPairs_okK h ks) fun pairs _ => ?_
    refine ok_bindK (collect_okK fun q _ => ?_) fun sent _ => ?_
    · simp only [h.noAddPath, Bool.false_eq_true, ↓reduceIte]
      exact ok_bindK (ok_pureK _) fun _ _ => ok_pureK _
    · refine ok_bindK (collect_okK fun g hg => ?_) fun gens _ => ok_pureK _
      refine ok_bindK (activate_okK h.policies (h.generation g (Array.mem_toList_iff.mp hg)) _)
        fun ogr _ => ?_
      cases ogr with
      | none => exact ok_pureK _
      | some gr =>
        simp only []
        exact ok_bindK (fromGenerated_okK (fun pol hp => callOk_of_bindK h.policies hp) _ _)
          fun b _ => ok_bindK (exportRoute_okK h.policies h.exportDefined b) fun _ _ => ok_pureK _
  · exact ok_pureK _

theorem mem_dedupInto'K {sent extra : Array Route} {y : Route}
    (h : y ∈ extra.foldl (fun acc x => if acc.contains x then acc else acc.push x) sent) :
    y ∈ sent ∨ y ∈ extra := by
  rw [← Array.foldl_toList] at h
  rcases mem_foldl_of_step (g := id) (fun acc a x hx => by
      split at hx
      · exact Or.inl hx
      · exact mem_push_step hx) extra.toList sent y h with h | ⟨a, ha, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Array.mem_toList_iff.mp ha)

theorem exportPairs_nextHopK {k : Router} {ks : RouterState} {s : Bgp.Session}
    {ps : Array (Route × Route)} (h : k.exportPairs ks s = .ok ps) :
    ∀ q ∈ ps, q.2.nextHopIp?.isSome = true := by
  intro q hq
  unfold Router.exportPairs at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hq
  case h_1 p _ =>
    obtain ⟨fromRib, hrib, h⟩ := ok_bind_invK h
    dsimp only at h
    have hsplit : ∃ fromMain, ps = fromRib ++ fromMain ∧ ∀ q ∈ fromMain, q.2.nextHopIp?.isSome = true := by
      split at h
      · simp [bind, Except.bind, pure, Except.pure] at h
        exact ⟨#[], by simp [h], by simp⟩
      · obtain ⟨fromMain, hm, h⟩ := ok_bind_invK h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        refine ⟨fromMain, h.symm, fun q hq => ?_⟩
        obtain ⟨r, _, ws, hws, hq⟩ := Reasoning.mem_collect hm hq
        split at hws
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
        · obtain ⟨o, ho, hws⟩ := ok_bind_invK hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r' => simp at hq; subst hq; exact exportMainRibRoute_nextHopK ho
    obtain ⟨fromMain, rfl, hmain⟩ := hsplit
    rcases Array.mem_append.mp hq with hq | hq
    · obtain ⟨r, _, ws, hws, hq⟩ := Reasoning.mem_collect hrib hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := ok_bind_invK hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r' => simp at hq; subst hq; exact exportRoute_nextHopK ho
      · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · exact hmain q hq

/-- What a router sends over a session without additional paths has a next-hop address. -/
theorem exports_nextHopK {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false) :
    ∀ y ∈ ys, y.nextHopIp?.isSome = true := by
  intro y hy
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := ok_bind_invK h
    obtain ⟨sent, hsent, h⟩ := ok_bind_invK h
    obtain ⟨gens, hgens, h⟩ := ok_bind_invK h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto'K hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := Reasoning.mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      rw [hyr]
      exact exportPairs_nextHopK hpairs _ (Array.mem_toList_iff.mp hq)
    · obtain ⟨g, _, zs, hzs, hy⟩ := Reasoning.mem_collect hgens hy
      obtain ⟨ogr, _, hzs⟩ := ok_bind_invK hzs
      cases ogr with
      | none => simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      | some gr =>
        simp only [] at hzs
        obtain ⟨b, _, hzs⟩ := ok_bind_invK hzs
        obtain ⟨o, ho, hzs⟩ := ok_bind_invK hzs
        simp only [pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs
        cases o with
        | none => simp at hy
        | some y' =>
          have hyy : y = y' := by simpa using hy
          rw [hyy]; exact exportRoute_nextHopK ho

/-- What a router needs for its update not to fail. `Dof` gives the default policies of each
configuration (`Policy.defaultNamesK`). -/
structure RouterOkK (net : Array Router) (Dof : Configuration → Array String) (r : Router) : Prop where
  policies : PoliciesOkK r.config (Dof r.config)
  noOspf : r.ospf = none
  isisFormat : isisFormatOkK r.config = true
  isisExport : ∀ pol, r.isisExport = some pol → callOkK r.config (Dof r.config) policyFuel false pol = true
  isisLinks : ∀ l ∈ r.isisLinks, ∃ k, net[l.sender]? = some k ∧ isisFormatOkK k.config = true
  bgpLinks : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ExportsOkK k (Dof k.config) l.session.reverse
  resolution : ∀ n, r.vrf.resolutionPolicy = some n → (r.config.routingPolicies.find? n).isSome = true
  generated : ∀ g ∈ r.vrf.generatedRoutes, ∀ n, g.generationPolicy = some n →
    (r.config.routingPolicies.find? n).isSome = true
  noAddPath : r.addPathSessions = #[]

theorem isisStep_okK {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkK net Dof r) (X : Nat → RouterState) (old : RouterState) :
    OkK (r.isisStep net X old) := by
  unfold Router.isisStep
  split
  · rename_i p _
    refine ok_bindK (isisAdmins_okK h.isisFormat) fun admin _ => ?_
    refine ok_bindK ?_ fun ext _ => ?_
    · unfold Router.isisOwn
      split
      · exact ok_pureK _
      · rename_i pol hpol
        exact collect_okK fun x _ =>
          ok_ret_toArrayK (isisRedistribute_okK h.isisFormat (h.isisExport pol hpol) x)
    · have hrec : ∀ level, OkK (r.isisReceived net X level admin) := by
        intro level
        refine collect_okK fun l hl => ?_
        obtain ⟨k, hk, hkf⟩ := h.isisLinks l (Array.mem_toList_iff.mp hl)
        simp only []
        split
        all_goals first
          | exact ok_pureK _
          | (rw [hk]
             simp only []
             split
             all_goals first
               | exact ok_pureK _
               | exact ok_bindK (isisAdmins_okK hkf) fun _ _ => ok_pureK _)
      exact ok_bindK (hrec _) fun _ _ => ok_bindK (hrec _) fun _ _ => ok_pureK _
  · exact ok_pureK _

theorem bgpStep_okK {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkK net Dof r) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    OkK (r.bgpStep net X old oldMain input) := by
  unfold Router.bgpStep
  split
  · rename_i p _
    refine ok_bindK (collect_okK ?_) fun _ _ => ?_
    · intro nm _
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind r.config.routingPolicies.find? with
      | none => exact ok_pureK _
      | some pol =>
        exact collect_okK fun x _ =>
          ok_ret_toArrayK (redistribute_okK (callOk_of_bindK h.policies hpol) _ x)
    refine ok_bindK (collect_okK fun a _ => ok_ret_toArrayK (announcementRoute_okK h.policies p a))
      fun _ _ => ?_
    refine ok_bindK (collect_okK fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hke⟩ := h.bgpLinks l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      refine ok_bindK (exports_okK hke _) fun xs hxs => ?_
      refine collect_okK fun x hx => ok_ret_toArrayK (importRoute_okK h.policies ?_)
      exact exports_nextHopK hxs hke.noAddPath x (Array.mem_toList_iff.mp hx)
    refine ok_bindK (collect_okK ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      all_goals first
        | exact ok_pureK _
        | exact ok_ret_toArrayK (importRoute_okK h.policies hx)
    refine ok_bindK (aggregateRoutes_okK h.policies _ _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pureK _

theorem activeStatics_okK {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkK net Dof r) (main : Rib) : OkK (r.activeStatics main) := by
  unfold Router.activeStatics
  refine collect_okK fun st _ => ?_
  dsimp only
  split
  all_goals first
    | exact ok_bindK (ok_pureK _) fun _ _ => ok_pureK _
    | exact ok_bindK (resolveStaticNextHopIp_okK h.policies h.resolution _ _ _) fun _ _ =>
        ok_bindK (ok_pureK _) fun _ _ => ok_pureK _

theorem generated_okK {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkK net Dof r) (main : Array Route) : OkK (r.generated main) := by
  unfold Router.generated
  split
  all_goals first
    | exact ok_pureK _
    | exact collect_okK fun g hg =>
        ok_ret_toArrayK (activate_okK h.policies (h.generated g (Array.mem_toList_iff.mp hg)) _)

/-- **A router's update never fails** when the router passes the checks and every route
announced to it has a next-hop address. -/
theorem step_okK {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkK net Dof r) (X : Nat → RouterState) {input : Input}
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) : OkK (r.step net X input) := by
  unfold Router.step
  refine ok_bindK (by simp only [Router.ospfStep, h.noOspf]; exact ok_pureK _) fun _ _ => ?_
  refine ok_bindK (isisStep_okK h X _) fun _ _ => ?_
  refine ok_bindK (bgpStep_okK h X _ _ hin) fun _ _ => ?_
  refine ok_bindK (activeStatics_okK h _) fun _ _ => ?_
  refine ok_bindK (generated_okK h _) fun _ _ => ?_
  refine ok_bindK (by rw [h.noAddPath]; exact ok_pureK _) fun _ _ => ?_
  refine ok_bindK ?_ fun _ _ => ok_pureK _
  rename_i hcol
  rw [h.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

/-! ## The check, computed -/

def exportsOkBK (k : Router) (D : Array String) (s : Bgp.Session) : Bool :=
  policiesOkBK k.config D && (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome &&
    !s.additionalPaths &&
    s.localEnd.peer.generatedRoutes.all fun g => match g.generationPolicy with
      | some n => (k.config.routingPolicies.find? n).isSome
      | none => true

theorem exportsOk_ofK {k : Router} {D : Array String} {s : Bgp.Session}
    (h : exportsOkBK k D s = true) : ExportsOkK k D s := by
  simp only [exportsOkBK, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
  obtain ⟨⟨⟨hp, hd⟩, ha⟩, hg⟩ := h
  refine ⟨policiesOk_ofK hp, hd, ha, fun g hgm n hn => ?_⟩
  have := hg g hgm
  rw [hn] at this
  exact this

/-- The checks of `RouterOkK`, computed, with the default policies of `Policy.defaultNamesK`. -/
def Network.routerOkBK (N : Network) (r : Router) : Bool :=
  policiesOkBK r.config (defaultNamesK r.config) && r.ospf.isNone && isisFormatOkK r.config &&
  (match r.isisExport with
    | some pol => callOkK r.config (defaultNamesK r.config) policyFuel false pol
    | none => true) &&
  r.isisLinks.all (fun l => match N.routers[l.sender]? with
    | some k => isisFormatOkK k.config
    | none => false) &&
  r.bgpLinks.all (fun l => match N.routers[l.sender]? with
    | some k => exportsOkBK k (defaultNamesK k.config) l.session.reverse
    | none => false) &&
  (match r.vrf.resolutionPolicy with
    | some n => (r.config.routingPolicies.find? n).isSome
    | none => true) &&
  r.vrf.generatedRoutes.all (fun g => match g.generationPolicy with
    | some n => (r.config.routingPolicies.find? n).isSome
    | none => true) &&
  r.addPathSessions.isEmpty

theorem routerOk_ofK {N : Network} {r : Router} (h : N.routerOkBK r = true) :
    RouterOkK N.routers (fun c => defaultNamesK c) r := by
  simp only [Network.routerOkBK, Bool.and_eq_true, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, ho⟩, hf⟩, he⟩, hil⟩, hbl⟩, hres⟩, hgen⟩, hadd⟩ := h
  refine ⟨policiesOk_ofK hp, ho, hf, ?_, ?_, ?_, ?_, ?_, hadd⟩
  · intro pol hpol; rw [hpol] at he; exact he
  · intro l hl
    have := hil l hl
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this
  · intro l hl
    have := hbl l hl
    split at this
    · exact ⟨_, ‹_›, exportsOk_ofK this⟩
    · cases this
  · intro n hn; rw [hn] at hres; exact hres
  · intro g hg n hn; have := hgen g hg; rw [hn] at this; exact this

/-- Every router of the network passes `routerOkBK`. -/
def Network.stepCheckK (N : Network) : Bool := N.routers.all N.routerOkBK

/-- **Updates never fail.** If the network passes `stepCheckK`, a router's update, from any
states and an input whose routes have next-hop addresses, is the result of its step. -/
theorem update_okK (N : Network) (hc : N.stepCheckK = true) (i : Fin N.size) (Y : N.system.States)
    (x : Input) (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st := by
  have hr : N.routerOkBK N.routers[i] = true := by
    simp only [Network.stepCheckK, Array.all_eq_true'] at hc
    exact hc _ (Array.getElem_mem _)
  obtain ⟨st, hst⟩ := step_okK (routerOk_ofK hr) (N.states Y) hx
  refine ⟨st, hst, ?_⟩
  show N.routers[i].update N.routers (N.states Y) x = st
  unfold Router.update
  rw [hst]

end Model

end LeanBatfish
