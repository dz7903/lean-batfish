import experiments.fattree.runs.trial.NoFailure
import LeanBatfishLib.Lemmas.Routing.Transfer
import LeanBatfishLib.Lemmas.Routing.Selection
import LeanBatfish.Model.Network

/-!
# Router updates that never fail

A router's update (`Router.update`) keeps the router's old state when Batfish would fail. For
a liveness proof this matters: a router whose updates fail never changes. `step_okT` proves
that a router's update succeeds, whatever the states it reads, from a check computed on the
network (`Network.stepCheckT`): its policies pass `Policy.callOkT`, the names it refers to are
defined, and its processes are of kinds the semantics models without failing; and from one
condition on its input: every route announced to it has a next-hop address.
-/

namespace LeanBatfish

open Std.Do Policy

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem ok_bind_invT {α β : Type} {x : EvalM α} {f : α → EvalM β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## Policies of a configuration -/

/-- Every policy of the configuration passes `callOkT` with the default policies `D`. -/
def PoliciesOkT (c : Configuration) (D : Array String) : Prop :=
  ∀ name p, c.routingPolicies.find? name = some p → callOkT c D policyFuel false p = true

def policiesOkBT (c : Configuration) (D : Array String) : Bool :=
  c.routingPolicies.all fun (_, p) => callOkT c D policyFuel false p

theorem policiesOk_ofT {c : Configuration} {D : Array String} (h : policiesOkBT c D = true) :
    PoliciesOkT c D := by
  intro name p hp
  simp only [policiesOkBT, Array.all_eq_true'] at h
  simp only [NameMap.find?, Option.map_eq_some_iff] at hp
  obtain ⟨⟨n, p'⟩, hfind, rfl⟩ := hp
  exact h _ (Array.mem_of_find?_eq_some hfind)

theorem process_named_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {name : String} {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p)
    {ctx : Context} (hctx : ctx.config = c) (out : Route) : OkT (Policy.process ctx p out) :=
  process_okT (D := D) (hctx ▸ hc name p hp)

theorem accepts_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) (r : Route) :
    OkT (Policy.accepts c p r) := by
  unfold Policy.accepts
  exact ok_bindT (process_named_okT hc hp rfl _) fun _ _ => ok_pureT _

/-! ## Moving routes -/

theorem exportRoute_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    (r : Route) : OkT (Bgp.exportRoute c s r) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact ok_pureT _
  | some pre =>
    simp only []
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      simp only []
      exact ok_bindT (process_named_okT hc hp rfl _) fun o _ => by split <;> exact ok_pureT _

/-- A route after export processing has a next-hop address. -/
theorem postExport_nextHopIpT (s : Bgp.Session) (nh : Option Ip) (r : Route) :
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
theorem exportRoute_nextHopT {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.exportRoute c s r = .ok (some y)) : y.nextHopIp?.isSome = true := by
  refine Reasoning.except_result (Q := fun o => ∀ y, o = some y → y.nextHopIp?.isSome = true) ?_ h y rfl
  mvcgen [Bgp.exportRoute, Reasoning.process_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals first | exact postExport_nextHopIpT _ _ _ | simp_all

theorem fromGenerated_okT {c : Configuration} {D : Array String} {g : Route}
    {attr : Option RoutingPolicy} (hattr : ∀ pol, attr = some pol → callOkT c D policyFuel false pol = true)
    (rid : Ip) (nh : NextHop) : OkT (Bgp.fromGenerated c g attr rid nh) := by
  unfold Bgp.fromGenerated
  cases attr with
  | none => exact ok_pureT _
  | some pol =>
    simp only []
    exact ok_bindT (process_okT (D := D) (hattr pol rfl)) fun _ _ => ok_pureT _

theorem exportMainRibRoute_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    {attr : Route → Option RoutingPolicy}
    (hattr : ∀ g pol, attr g = some pol → callOkT c D policyFuel false pol = true) (r : Route) :
    OkT (Bgp.exportMainRibRoute c s r attr) := by
  have tail : ∀ b, OkT (match c.routingPolicies.find? s.localEnd.af.exportPolicy with
      | some policy => do
        let o ← Policy.process (Bgp.policyContext c s .out r) policy b
        if (!o.accepted) = true then pure none else pure (some (Bgp.postExport s none o.output))
      | _ => throw (toString "undefined BGP export policy " ++ toString s.localEnd.af.exportPolicy)) := by
    intro b
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      exact ok_bindT (process_named_okT hc hp rfl _) fun o _ => by split <;> exact ok_pureT _
  unfold Bgp.exportMainRibRoute
  dsimp only
  split
  · exact ok_bindT (fromGenerated_okT (hattr r) _ _) fun b _ => tail b
  · exact ok_bindT (ok_pureT _) fun b _ => tail b

theorem exportMainRibRoute_nextHopT {c : Configuration} {s : Bgp.Session} {r y : Route}
    {attr : Route → Option RoutingPolicy}
    (h : Bgp.exportMainRibRoute c s r attr = .ok (some y)) : y.nextHopIp?.isSome = true := by
  refine Reasoning.except_result (Q := fun o => ∀ y, o = some y → y.nextHopIp?.isSome = true) ?_ h y rfl
  mvcgen [Bgp.exportMainRibRoute, Reasoning.process_spec, Reasoning.fromGenerated_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals first | exact postExport_nextHopIpT _ _ _ | simp_all

theorem importRoute_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {s : Bgp.Session} {r : Route} (hnh : r.nextHopIp?.isSome = true) :
    OkT (Bgp.importRoute c s r) := by
  unfold Bgp.importRoute
  cases hb : r.bgp with
  | none => exact ok_pureT _
  | some attrs =>
    simp only []
    split
    · exact ok_pureT _
    · cases hn : r.nextHopIp? with
      | none => rw [hn] at hnh; cases hnh
      | some nhip =>
        simp only []
        split
        · exact ok_pureT _
        · rename_i pol hpol
          simp only [Option.bind_eq_some_iff] at hpol
          obtain ⟨name, _, hpol⟩ := hpol
          exact ok_bindT (process_named_okT hc hpol rfl _) fun _ _ => ok_pureT _

theorem redistribute_okT {c : Configuration} {D : Array String} {p : BgpProcess}
    {pol : RoutingPolicy} (hpol : callOkT c D policyFuel false pol = true) (mech : OriginMechanism)
    (r : Route) : OkT (Bgp.redistribute c p pol mech r) := by
  unfold Bgp.redistribute
  split
  · exact ok_pureT _
  · exact ok_bindT (process_okT (D := D) hpol) fun _ _ => ok_pureT _

/-- The configuration's format is one whose IS-IS distances are modeled. -/
def isisFormatOkT (c : Configuration) : Bool :=
  c.configurationFormat ∈ ["JUNIPER", "JUNIPER_SWITCH", "FLAT_JUNIPER"] ||
    c.configurationFormat ∈ ["ARISTA", "CISCO_IOS", "CISCO_IOS_XR", "CISCO_NX"]

theorem isisAdminCost_okT {c : Configuration} (h : isisFormatOkT c = true) {proto : RoutingProtocol}
    (hp : proto ∈ [.isisL1, .isisL2, .isisEl1, .isisEl2]) : OkT (Isis.adminCost c proto) := by
  simp only [isisFormatOkT, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Isis.adminCost
  rcases hp with rfl | rfl | rfl | rfl <;> simp only [] <;>
    rcases h with h | h <;> simp [h] <;> first | exact ok_pureT _ | skip
  all_goals split <;> first | exact ok_pureT _ | (split <;> first | exact ok_pureT _ | simp_all)

theorem isisAdmins_okT {c : Configuration} (h : isisFormatOkT c = true) : OkT (Isis.admins c) := by
  unfold Isis.admins
  exact ok_bindT (isisAdminCost_okT h (by simp)) fun _ _ =>
    ok_bindT (isisAdminCost_okT h (by simp)) fun _ _ =>
    ok_bindT (isisAdminCost_okT h (by simp)) fun _ _ =>
    ok_bindT (isisAdminCost_okT h (by simp)) fun _ _ => ok_pureT _

theorem isisRedistribute_okT {c : Configuration} {D : Array String} (h : isisFormatOkT c = true)
    {p : IsisProcess} {pol : RoutingPolicy} (hpol : callOkT c D policyFuel false pol = true)
    (r : Route) : OkT (Isis.redistribute c p pol r) := by
  unfold Isis.redistribute
  split
  · exact ok_pureT _
  · refine ok_bindT (isisAdminCost_okT h (by split <;> simp)) fun _ _ => ?_
    exact ok_bindT (process_okT (D := D) hpol) fun _ _ => ok_pureT _

/-! ## Totality as triples -/

theorem ok_of_tripleT {α : Type} {x : EvalM α} (h : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄) : OkT x := by
  have := h True.intro
  cases hx : x with
  | error e =>
    rw [hx] at this
    have h' : (wp⟦(throw e : Except String α)⟧ (fun _ => ⌜True⌝, ExceptConds.false)).down := this
    simp at h'
  | ok a => exact ⟨a, rfl⟩

theorem triple_of_okT {α : Type} {x : EvalM α} (h : OkT x) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by
  obtain ⟨a, rfl⟩ := h
  mvcgen

theorem process_totalT (D : Array String) (ctx : Context) (p : RoutingPolicy) (out : Route) :
    ⦃⌜callOkT ctx.config D policyFuel false p = true⌝⦄ Policy.process ctx p out ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  exact triple_of_okT (process_okT (output := out) h) True.intro

theorem accepts_totalT (D : Array String) (c : Configuration) (p : RoutingPolicy) (r : Route) :
    ⦃⌜callOkT c D policyFuel false p = true⌝⦄ Policy.accepts c p r ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  refine triple_of_okT ?_ True.intro
  unfold Policy.accepts
  exact ok_bindT (process_okT (D := D) h) fun _ _ => ok_pureT _

/-! ## Generated routes, aggregates, static routes, announcements -/

theorem activate_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {g : GeneratedRoute}
    (hdef : ∀ n, g.generationPolicy = some n → (c.routingPolicies.find? n).isSome = true)
    (cs : Array Route) : OkT (g.activate c cs) := by
  have hP := process_totalT D
  unfold GeneratedRoute.activate
  cases hg : g.generationPolicy with
  | none => exact ok_pureT _
  | some name =>
    have hd := hdef name hg
    cases hp : c.routingPolicies.find? name with
    | none => rw [hp] at hd; cases hd
    | some pol =>
      have hpol := hc name pol hp
      refine ok_of_tripleT ?_
      mvcgen [hP]
      invariants
      · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
          (onReturn := fun _ _ => ⌜True⌝) (onExcept := ExceptConds.false)
      all_goals (try simp +zetaDelta only [])
      all_goals simp_all

theorem filterM_totalT {α : Type} (xs : Array α) (f : α → EvalM Bool) :
    ⦃⌜∀ y ∈ xs, OkT (f y)⌝⦄ xs.filterM f ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  exact triple_of_okT (ok_filterMT h) True.intro

theorem callOk_of_bindT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {o : Option String} {p : RoutingPolicy} (h : o.bind c.routingPolicies.find? = some p) :
    callOkT c D policyFuel false p = true := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨name, _, h⟩ := h
  exact hc name p h

theorem aggregateRoutes_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    (p : BgpProcess) (cur : Array Route) (main : Rib) : OkT (Bgp.aggregateRoutes c p cur main) := by
  have hP := process_totalT D
  have hA := accepts_totalT D
  refine ok_of_tripleT ?_
  mvcgen [Bgp.aggregateRoutes, hP, hA]
  invariants
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  all_goals (try simp +zetaDelta only [])
  all_goals first
    | (simp_all; done)
    | exact callOk_of_bindT hc ‹_›

theorem resolveStaticNextHopIp_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    {v : Vrf} (hres : ∀ n, v.resolutionPolicy = some n → (c.routingPolicies.find? n).isSome = true)
    (rib : Rib) (ip : Ip) (recursive : Bool) :
    OkT (resolveStaticNextHopIp c v rib ip recursive) := by
  have hR : ∀ r, OkT (resolutionAllowed c v r) := by
    intro r
    unfold resolutionAllowed
    split
    · exact ok_pureT _
    · rename_i name hv
      split
      · rename_i pol hp; exact accepts_okT hc hp r
      · rename_i hp; have := hres name hv; simp_all
  refine ok_of_tripleT ?_
  mvcgen [resolveStaticNextHopIp, Rib.longestPrefixMatch, filterM_totalT]
  invariants
  · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
      (onReturn := fun _ _ => ⌜True⌝) (onExcept := ExceptConds.false)
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr ⟨_, rfl, trivial⟩
    | (simp; done)
    | (intro y _
       split
       · exact ok_pureT _
       · split
         · exact ok_pureT _
         · split
           · exact ok_pureT _
           · exact hR y)

theorem announcementRoute_okT {c : Configuration} {D : Array String} (hc : PoliciesOkT c D)
    (p : BgpProcess) (a : Announcement) : OkT (Bgp.announcementRoute c p a) := by
  have hP := process_totalT D
  refine ok_of_tripleT ?_
  mvcgen [Bgp.announcementRoute, hP]
  all_goals (try simp +zetaDelta only [])
  all_goals first
    | (simp_all; done)
    | exact callOk_of_bindT hc ‹_›

/-! ## A router's update -/

namespace Model

theorem collect_okT {α β : Type} {xs : List α} {f : α → EvalM (Array β)}
    (h : ∀ x ∈ xs, OkT (f x)) : OkT (Router.collect xs f) := by
  induction xs with
  | nil => exact ok_pureT _
  | cons x xs ih =>
    simp only [Router.collect]
    exact ok_bindT (h x (by simp)) fun _ _ =>
      ok_bindT (ih fun y hy => h y (by simp [hy])) fun _ _ => ok_pureT _

theorem ok_ret_toArrayT {β : Type} {m : EvalM (Option β)} (h : OkT m) :
    OkT (do return (← m).toArray : EvalM (Array β)) :=
  ok_bindT h fun _ _ => ok_pureT _

/-- The attribute policy of a generated route of router `k`, as exports look it up. -/
def attrPolicyOfT (k : Router) (g : Route) : Option RoutingPolicy :=
  (k.vrf.generatedRoutes.find? (·.network == g.network)).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

theorem attrPolicyOf_okT {k : Router} {D : Array String} (hc : PoliciesOkT k.config D)
    (g : Route) (pol : RoutingPolicy) (h : attrPolicyOfT k g = some pol) :
    callOkT k.config D policyFuel false pol = true := by
  simp only [attrPolicyOfT, Option.bind_eq_some_iff] at h
  obtain ⟨gr, _, n, _, h⟩ := h
  exact hc n pol h

/-- What a router needs for its exports over session `s` not to fail. -/
structure ExportsOkT (k : Router) (D : Array String) (s : Bgp.Session) : Prop where
  policies : PoliciesOkT k.config D
  exportDefined : (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true
  noAddPath : s.additionalPaths = false
  generation : ∀ g ∈ s.localEnd.peer.generatedRoutes, ∀ n, g.generationPolicy = some n →
    (k.config.routingPolicies.find? n).isSome = true

theorem exportPairs_okT {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOkT k D s)
    (ks : RouterState) : OkT (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · rename_i p _
    refine ok_bindT (collect_okT fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bindT (exportRoute_okT h.policies h.exportDefined r) fun _ _ => ok_pureT _
      · exact ok_pureT _
    · dsimp only
      split
      · exact ok_bindT (ok_pureT _) fun _ _ => ok_pureT _
      · refine ok_bindT (collect_okT fun r _ => ?_) fun _ _ => ok_pureT _
        split
        · exact ok_pureT _
        · exact ok_bindT (exportMainRibRoute_okT (attr := attrPolicyOfT k) h.policies h.exportDefined
            (attrPolicyOf_okT h.policies) r) fun _ _ => ok_pureT _
  · exact ok_pureT _

theorem exports_okT {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOkT k D s)
    (ks : RouterState) : OkT (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    refine ok_bindT (exportPairs_okT h ks) fun pairs _ => ?_
    refine ok_bindT (collect_okT fun q _ => ?_) fun sent _ => ?_
    · simp only [h.noAddPath, Bool.false_eq_true, ↓reduceIte]
      exact ok_bindT (ok_pureT _) fun _ _ => ok_pureT _
    · refine ok_bindT (collect_okT fun g hg => ?_) fun gens _ => ok_pureT _
      refine ok_bindT (activate_okT h.policies (h.generation g (Array.mem_toList_iff.mp hg)) _)
        fun ogr _ => ?_
      cases ogr with
      | none => exact ok_pureT _
      | some gr =>
        simp only []
        exact ok_bindT (fromGenerated_okT (fun pol hp => callOk_of_bindT h.policies hp) _ _)
          fun b _ => ok_bindT (exportRoute_okT h.policies h.exportDefined b) fun _ _ => ok_pureT _
  · exact ok_pureT _

theorem mem_dedupIntoT' {sent extra : Array Route} {y : Route}
    (h : y ∈ extra.foldl (fun acc x => if acc.contains x then acc else acc.push x) sent) :
    y ∈ sent ∨ y ∈ extra := by
  rw [← Array.foldl_toList] at h
  rcases mem_foldl_of_step (g := id) (fun acc a x hx => by
      split at hx
      · exact Or.inl hx
      · exact mem_push_step hx) extra.toList sent y h with h | ⟨a, ha, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Array.mem_toList_iff.mp ha)

theorem exportPairs_nextHopT {k : Router} {ks : RouterState} {s : Bgp.Session}
    {ps : Array (Route × Route)} (h : k.exportPairs ks s = .ok ps) :
    ∀ q ∈ ps, q.2.nextHopIp?.isSome = true := by
  intro q hq
  unfold Router.exportPairs at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hq
  case h_1 p _ =>
    obtain ⟨fromRib, hrib, h⟩ := ok_bind_invT h
    dsimp only at h
    have hsplit : ∃ fromMain, ps = fromRib ++ fromMain ∧ ∀ q ∈ fromMain, q.2.nextHopIp?.isSome = true := by
      split at h
      · simp [bind, Except.bind, pure, Except.pure] at h
        exact ⟨#[], by simp [h], by simp⟩
      · obtain ⟨fromMain, hm, h⟩ := ok_bind_invT h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        refine ⟨fromMain, h.symm, fun q hq => ?_⟩
        obtain ⟨r, _, ws, hws, hq⟩ := Reasoning.mem_collect hm hq
        split at hws
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
        · obtain ⟨o, ho, hws⟩ := ok_bind_invT hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r' => simp at hq; subst hq; exact exportMainRibRoute_nextHopT ho
    obtain ⟨fromMain, rfl, hmain⟩ := hsplit
    rcases Array.mem_append.mp hq with hq | hq
    · obtain ⟨r, _, ws, hws, hq⟩ := Reasoning.mem_collect hrib hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := ok_bind_invT hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r' => simp at hq; subst hq; exact exportRoute_nextHopT ho
      · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · exact hmain q hq

/-- What a router sends over a session without additional paths has a next-hop address. -/
theorem exports_nextHopT {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false) :
    ∀ y ∈ ys, y.nextHopIp?.isSome = true := by
  intro y hy
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := ok_bind_invT h
    obtain ⟨sent, hsent, h⟩ := ok_bind_invT h
    obtain ⟨gens, hgens, h⟩ := ok_bind_invT h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupIntoT' hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := Reasoning.mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      rw [hyr]
      exact exportPairs_nextHopT hpairs _ (Array.mem_toList_iff.mp hq)
    · obtain ⟨g, _, zs, hzs, hy⟩ := Reasoning.mem_collect hgens hy
      obtain ⟨ogr, _, hzs⟩ := ok_bind_invT hzs
      cases ogr with
      | none => simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      | some gr =>
        simp only [] at hzs
        obtain ⟨b, _, hzs⟩ := ok_bind_invT hzs
        obtain ⟨o, ho, hzs⟩ := ok_bind_invT hzs
        simp only [pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs
        cases o with
        | none => simp at hy
        | some y' =>
          have hyy : y = y' := by simpa using hy
          rw [hyy]; exact exportRoute_nextHopT ho

/-- What a router needs for its update not to fail. `Dof` gives the default policies of each
configuration (`Policy.defaultNamesT`). -/
structure RouterOkT (net : Array Router) (Dof : Configuration → Array String) (r : Router) : Prop where
  policies : PoliciesOkT r.config (Dof r.config)
  noOspf : r.ospf = none
  isisFormat : isisFormatOkT r.config = true
  isisExport : ∀ pol, r.isisExport = some pol → callOkT r.config (Dof r.config) policyFuel false pol = true
  isisLinks : ∀ l ∈ r.isisLinks, ∃ k, net[l.sender]? = some k ∧ isisFormatOkT k.config = true
  bgpLinks : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ExportsOkT k (Dof k.config) l.session.reverse
  resolution : ∀ n, r.vrf.resolutionPolicy = some n → (r.config.routingPolicies.find? n).isSome = true
  generated : ∀ g ∈ r.vrf.generatedRoutes, ∀ n, g.generationPolicy = some n →
    (r.config.routingPolicies.find? n).isSome = true
  noAddPath : r.addPathSessions = #[]

theorem isisStep_okT {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkT net Dof r) (X : Nat → RouterState) (old : RouterState) :
    OkT (r.isisStep net X old) := by
  unfold Router.isisStep
  split
  · rename_i p _
    refine ok_bindT (isisAdmins_okT h.isisFormat) fun admin _ => ?_
    refine ok_bindT ?_ fun ext _ => ?_
    · unfold Router.isisOwn
      split
      · exact ok_pureT _
      · rename_i pol hpol
        exact collect_okT fun x _ =>
          ok_ret_toArrayT (isisRedistribute_okT h.isisFormat (h.isisExport pol hpol) x)
    · have hrec : ∀ level, OkT (r.isisReceived net X level admin) := by
        intro level
        refine collect_okT fun l hl => ?_
        obtain ⟨k, hk, hkf⟩ := h.isisLinks l (Array.mem_toList_iff.mp hl)
        simp only []
        split
        all_goals first
          | exact ok_pureT _
          | (rw [hk]
             simp only []
             split
             all_goals first
               | exact ok_pureT _
               | exact ok_bindT (isisAdmins_okT hkf) fun _ _ => ok_pureT _)
      exact ok_bindT (hrec _) fun _ _ => ok_bindT (hrec _) fun _ _ => ok_pureT _
  · exact ok_pureT _

theorem bgpStep_okT {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkT net Dof r) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    OkT (r.bgpStep net X old oldMain input) := by
  unfold Router.bgpStep
  split
  · rename_i p _
    refine ok_bindT (collect_okT ?_) fun _ _ => ?_
    · intro nm _
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind r.config.routingPolicies.find? with
      | none => exact ok_pureT _
      | some pol =>
        exact collect_okT fun x _ =>
          ok_ret_toArrayT (redistribute_okT (callOk_of_bindT h.policies hpol) _ x)
    refine ok_bindT (collect_okT fun a _ => ok_ret_toArrayT (announcementRoute_okT h.policies p a))
      fun _ _ => ?_
    refine ok_bindT (collect_okT fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hke⟩ := h.bgpLinks l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      refine ok_bindT (exports_okT hke _) fun xs hxs => ?_
      refine collect_okT fun x hx => ok_ret_toArrayT (importRoute_okT h.policies ?_)
      exact exports_nextHopT hxs hke.noAddPath x (Array.mem_toList_iff.mp hx)
    refine ok_bindT (collect_okT ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      all_goals first
        | exact ok_pureT _
        | exact ok_ret_toArrayT (importRoute_okT h.policies hx)
    refine ok_bindT (aggregateRoutes_okT h.policies _ _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pureT _

theorem activeStatics_okT {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkT net Dof r) (main : Rib) : OkT (r.activeStatics main) := by
  unfold Router.activeStatics
  refine collect_okT fun st _ => ?_
  dsimp only
  split
  all_goals first
    | exact ok_bindT (ok_pureT _) fun _ _ => ok_pureT _
    | exact ok_bindT (resolveStaticNextHopIp_okT h.policies h.resolution _ _ _) fun _ _ =>
        ok_bindT (ok_pureT _) fun _ _ => ok_pureT _

theorem generated_okT {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkT net Dof r) (main : Array Route) : OkT (r.generated main) := by
  unfold Router.generated
  split
  all_goals first
    | exact ok_pureT _
    | exact collect_okT fun g hg =>
        ok_ret_toArrayT (activate_okT h.policies (h.generated g (Array.mem_toList_iff.mp hg)) _)

/-- **A router's update never fails** when the router passes the checks and every route
announced to it has a next-hop address. -/
theorem step_okT {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOkT net Dof r) (X : Nat → RouterState) {input : Input}
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) : OkT (r.step net X input) := by
  unfold Router.step
  refine ok_bindT (by simp only [Router.ospfStep, h.noOspf]; exact ok_pureT _) fun _ _ => ?_
  refine ok_bindT (isisStep_okT h X _) fun _ _ => ?_
  refine ok_bindT (bgpStep_okT h X _ _ hin) fun _ _ => ?_
  refine ok_bindT (activeStatics_okT h _) fun _ _ => ?_
  refine ok_bindT (generated_okT h _) fun _ _ => ?_
  refine ok_bindT (by rw [h.noAddPath]; exact ok_pureT _) fun _ _ => ?_
  refine ok_bindT ?_ fun _ _ => ok_pureT _
  rename_i hcol
  rw [h.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

/-! ## The check, computed -/

def exportsOkBT (k : Router) (D : Array String) (s : Bgp.Session) : Bool :=
  policiesOkBT k.config D && (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome &&
    !s.additionalPaths &&
    s.localEnd.peer.generatedRoutes.all fun g => match g.generationPolicy with
      | some n => (k.config.routingPolicies.find? n).isSome
      | none => true

theorem exportsOk_ofT {k : Router} {D : Array String} {s : Bgp.Session}
    (h : exportsOkBT k D s = true) : ExportsOkT k D s := by
  simp only [exportsOkBT, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
  obtain ⟨⟨⟨hp, hd⟩, ha⟩, hg⟩ := h
  refine ⟨policiesOk_ofT hp, hd, ha, fun g hgm n hn => ?_⟩
  have := hg g hgm
  rw [hn] at this
  exact this

/-- The checks of `RouterOkT`, computed, with the default policies of `Policy.defaultNamesT`. -/
def Network.routerOkBT (N : Network) (r : Router) : Bool :=
  policiesOkBT r.config (defaultNamesT r.config) && r.ospf.isNone && isisFormatOkT r.config &&
  (match r.isisExport with
    | some pol => callOkT r.config (defaultNamesT r.config) policyFuel false pol
    | none => true) &&
  r.isisLinks.all (fun l => match N.routers[l.sender]? with
    | some k => isisFormatOkT k.config
    | none => false) &&
  r.bgpLinks.all (fun l => match N.routers[l.sender]? with
    | some k => exportsOkBT k (defaultNamesT k.config) l.session.reverse
    | none => false) &&
  (match r.vrf.resolutionPolicy with
    | some n => (r.config.routingPolicies.find? n).isSome
    | none => true) &&
  r.vrf.generatedRoutes.all (fun g => match g.generationPolicy with
    | some n => (r.config.routingPolicies.find? n).isSome
    | none => true) &&
  r.addPathSessions.isEmpty

theorem routerOk_ofT {N : Network} {r : Router} (h : N.routerOkBT r = true) :
    RouterOkT N.routers (fun c => defaultNamesT c) r := by
  simp only [Network.routerOkBT, Bool.and_eq_true, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, ho⟩, hf⟩, he⟩, hil⟩, hbl⟩, hres⟩, hgen⟩, hadd⟩ := h
  refine ⟨policiesOk_ofT hp, ho, hf, ?_, ?_, ?_, ?_, ?_, hadd⟩
  · intro pol hpol; rw [hpol] at he; exact he
  · intro l hl
    have := hil l hl
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this
  · intro l hl
    have := hbl l hl
    split at this
    · exact ⟨_, ‹_›, exportsOk_ofT this⟩
    · cases this
  · intro n hn; rw [hn] at hres; exact hres
  · intro g hg n hn; have := hgen g hg; rw [hn] at this; exact this

/-- Every router of the network passes `routerOkBT`. -/
def Network.stepCheckT (N : Network) : Bool := N.routers.all N.routerOkBT

/-- **Updates never fail.** If the network passes `stepCheckT`, a router's update, from any
states and an input whose routes have next-hop addresses, is the result of its step. -/
theorem update_okT (N : Network) (hc : N.stepCheckT = true) (i : Fin N.size) (Y : N.system.States)
    (x : Input) (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st := by
  have hr : N.routerOkBT N.routers[i] = true := by
    simp only [Network.stepCheckT, Array.all_eq_true'] at hc
    exact hc _ (Array.getElem_mem _)
  obtain ⟨st, hst⟩ := step_okT (routerOk_ofT hr) (N.states Y) hx
  refine ⟨st, hst, ?_⟩
  show N.routers[i].update N.routers (N.states Y) x = st
  unfold Router.update
  rw [hst]

end Model

end LeanBatfish
