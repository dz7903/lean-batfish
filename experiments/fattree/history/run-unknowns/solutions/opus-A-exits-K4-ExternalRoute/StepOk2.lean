-- Copied from LeanBatfishLib/Lemmas/Model/StepOk.lean, on top of `NoFail.lean`.
import experiments.fattree.runs.trial.NoFail
import LeanBatfishLib.Lemmas.Model.StepOk
import LeanBatfishLib.Lemmas.Routing.Transfer
import LeanBatfishLib.Lemmas.Routing.Selection
import LeanBatfish.Model.Network

/-!
# Router updates that never fail

A router's update (`Router.update`) keeps the router's old state when Batfish would fail. For
a liveness proof this matters: a router whose updates fail never changes. `step_ok` proves
that a router's update succeeds, whatever the states it reads, from a check computed on the
network (`Network.stepCheck`): its policies pass `Policy.callOk`, the names it refers to are
defined, and its processes are of kinds the semantics models without failing; and from one
condition on its input: every route announced to it has a next-hop address.
-/

namespace LeanBatfish.NF2

open Std.Do Policy.NF
open Policy hiding Good aplOk apmOk apm_ok asListOk asOk asPathInput_ok asValue callOk cmOk community_ok csOk csmOk csm_ok defaultNames defaultOk evalAdmin_ok evalAsList_ok evalAs_ok evalLong_ok evalNextHop_ok evalOk execOk liftEval_ok liftEval_spec longOk mapM_evalAs nextHopOk ok_allM ok_anyM ok_filterM ok_list_allM ok_list_anyM ok_list_foldlM ok_list_forIn ok_list_mapM ok_mapM ok_pure ok_sound permits_ok process_ok regexFind_ok regexOk seqOk setsDefault staticOk stmtsOk triple_ok wp_apply  Ok ok_bind

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem ok_bind_inv {α β : Type} {x : EvalM α} {f : α → EvalM β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## Policies of a configuration -/

/-- Every policy of the configuration passes `callOk` with the default policies `D`. -/
def PoliciesOk (c : Configuration) (D : Array String) : Prop :=
  ∀ name p, c.routingPolicies.find? name = some p → callOk c D policyFuel false p = true

def policiesOkB (c : Configuration) (D : Array String) : Bool :=
  c.routingPolicies.all fun (_, p) => callOk c D policyFuel false p

theorem policiesOk_of {c : Configuration} {D : Array String} (h : policiesOkB c D = true) :
    PoliciesOk c D := by
  intro name p hp
  simp only [policiesOkB, Array.all_eq_true'] at h
  simp only [NameMap.find?, Option.map_eq_some_iff] at hp
  obtain ⟨⟨n, p'⟩, hfind, rfl⟩ := hp
  exact h _ (Array.mem_of_find?_eq_some hfind)

theorem process_named_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {name : String} {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p)
    {ctx : Context} (hctx : ctx.config = c) (out : Route) : Ok (Policy.process ctx p out) :=
  process_ok (D := D) (hctx ▸ hc name p hp)

theorem accepts_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) (r : Route) :
    Ok (Policy.accepts c p r) := by
  unfold Policy.accepts
  exact ok_bind (process_named_ok hc hp rfl _) fun _ _ => ok_pure _

/-! ## Moving routes -/

theorem exportRoute_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    (r : Route) : Ok (Bgp.exportRoute c s r) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact ok_pure _
  | some pre =>
    simp only []
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      simp only []
      exact ok_bind (process_named_ok hc hp rfl _) fun o _ => by split <;> exact ok_pure _

/-- A route after export processing has a next-hop address. -/
theorem postExport_nextHopIp (s : Bgp.Session) (nh : Option Ip) (r : Route) :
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
theorem exportRoute_nextHop {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.exportRoute c s r = .ok (some y)) : y.nextHopIp?.isSome = true := by
  refine Reasoning.except_result (Q := fun o => ∀ y, o = some y → y.nextHopIp?.isSome = true) ?_ h y rfl
  mvcgen [Bgp.exportRoute, Reasoning.process_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals first | exact postExport_nextHopIp _ _ _ | simp_all

theorem fromGenerated_ok {c : Configuration} {D : Array String} {g : Route}
    {attr : Option RoutingPolicy} (hattr : ∀ pol, attr = some pol → callOk c D policyFuel false pol = true)
    (rid : Ip) (nh : NextHop) : Ok (Bgp.fromGenerated c g attr rid nh) := by
  unfold Bgp.fromGenerated
  cases attr with
  | none => exact ok_pure _
  | some pol =>
    simp only []
    exact ok_bind (process_ok (D := D) (hattr pol rfl)) fun _ _ => ok_pure _

theorem exportMainRibRoute_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    {attr : Route → Option RoutingPolicy}
    (hattr : ∀ g pol, attr g = some pol → callOk c D policyFuel false pol = true) (r : Route) :
    Ok (Bgp.exportMainRibRoute c s r attr) := by
  have tail : ∀ b, Ok (match c.routingPolicies.find? s.localEnd.af.exportPolicy with
      | some policy => do
        let o ← Policy.process (Bgp.policyContext c s .out r) policy b
        if (!o.accepted) = true then pure none else pure (some (Bgp.postExport s none o.output))
      | _ => throw (toString "undefined BGP export policy " ++ toString s.localEnd.af.exportPolicy)) := by
    intro b
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      exact ok_bind (process_named_ok hc hp rfl _) fun o _ => by split <;> exact ok_pure _
  unfold Bgp.exportMainRibRoute
  dsimp only
  split
  · exact ok_bind (fromGenerated_ok (hattr r) _ _) fun b _ => tail b
  · exact ok_bind (ok_pure _) fun b _ => tail b

theorem exportMainRibRoute_nextHop {c : Configuration} {s : Bgp.Session} {r y : Route}
    {attr : Route → Option RoutingPolicy}
    (h : Bgp.exportMainRibRoute c s r attr = .ok (some y)) : y.nextHopIp?.isSome = true := by
  refine Reasoning.except_result (Q := fun o => ∀ y, o = some y → y.nextHopIp?.isSome = true) ?_ h y rfl
  mvcgen [Bgp.exportMainRibRoute, Reasoning.process_spec, Reasoning.fromGenerated_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals first | exact postExport_nextHopIp _ _ _ | simp_all

theorem importRoute_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {s : Bgp.Session} {r : Route} (hnh : r.nextHopIp?.isSome = true) :
    Ok (Bgp.importRoute c s r) := by
  unfold Bgp.importRoute
  cases hb : r.bgp with
  | none => exact ok_pure _
  | some attrs =>
    simp only []
    split
    · exact ok_pure _
    · cases hn : r.nextHopIp? with
      | none => rw [hn] at hnh; cases hnh
      | some nhip =>
        simp only []
        split
        · exact ok_pure _
        · rename_i pol hpol
          simp only [Option.bind_eq_some_iff] at hpol
          obtain ⟨name, _, hpol⟩ := hpol
          exact ok_bind (process_named_ok hc hpol rfl _) fun _ _ => ok_pure _

theorem redistribute_ok {c : Configuration} {D : Array String} {p : BgpProcess}
    {pol : RoutingPolicy} (hpol : callOk c D policyFuel false pol = true) (mech : OriginMechanism)
    (r : Route) : Ok (Bgp.redistribute c p pol mech r) := by
  unfold Bgp.redistribute
  split
  · exact ok_pure _
  · exact ok_bind (process_ok (D := D) hpol) fun _ _ => ok_pure _

/-- The configuration's format is one whose IS-IS distances are modeled. -/
def isisFormatOk (c : Configuration) : Bool :=
  c.configurationFormat ∈ ["JUNIPER", "JUNIPER_SWITCH", "FLAT_JUNIPER"] ||
    c.configurationFormat ∈ ["ARISTA", "CISCO_IOS", "CISCO_IOS_XR", "CISCO_NX"]

theorem isisAdminCost_ok {c : Configuration} (h : isisFormatOk c = true) {proto : RoutingProtocol}
    (hp : proto ∈ [.isisL1, .isisL2, .isisEl1, .isisEl2]) : Ok (Isis.adminCost c proto) := by
  simp only [isisFormatOk, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Isis.adminCost
  rcases hp with rfl | rfl | rfl | rfl <;> simp only [] <;>
    rcases h with h | h <;> simp [h] <;> first | exact ok_pure _ | skip
  all_goals split <;> first | exact ok_pure _ | (split <;> first | exact ok_pure _ | simp_all)

theorem isisAdmins_ok {c : Configuration} (h : isisFormatOk c = true) : Ok (Isis.admins c) := by
  unfold Isis.admins
  exact ok_bind (isisAdminCost_ok h (by simp)) fun _ _ =>
    ok_bind (isisAdminCost_ok h (by simp)) fun _ _ =>
    ok_bind (isisAdminCost_ok h (by simp)) fun _ _ =>
    ok_bind (isisAdminCost_ok h (by simp)) fun _ _ => ok_pure _

theorem isisRedistribute_ok {c : Configuration} {D : Array String} (h : isisFormatOk c = true)
    {p : IsisProcess} {pol : RoutingPolicy} (hpol : callOk c D policyFuel false pol = true)
    (r : Route) : Ok (Isis.redistribute c p pol r) := by
  unfold Isis.redistribute
  split
  · exact ok_pure _
  · refine ok_bind (isisAdminCost_ok h (by split <;> simp)) fun _ _ => ?_
    exact ok_bind (process_ok (D := D) hpol) fun _ _ => ok_pure _

/-! ## Totality as triples -/

theorem ok_of_triple {α : Type} {x : EvalM α} (h : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄) : Ok x := by
  have := h True.intro
  cases hx : x with
  | error e =>
    rw [hx] at this
    have h' : (wp⟦(throw e : Except String α)⟧ (fun _ => ⌜True⌝, ExceptConds.false)).down := this
    simp at h'
  | ok a => exact ⟨a, rfl⟩

theorem triple_of_ok {α : Type} {x : EvalM α} (h : Ok x) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by
  obtain ⟨a, rfl⟩ := h
  mvcgen

theorem process_total (D : Array String) (ctx : Context) (p : RoutingPolicy) (out : Route) :
    ⦃⌜callOk ctx.config D policyFuel false p = true⌝⦄ Policy.process ctx p out ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  exact triple_of_ok (process_ok (output := out) h) True.intro

theorem accepts_total (D : Array String) (c : Configuration) (p : RoutingPolicy) (r : Route) :
    ⦃⌜callOk c D policyFuel false p = true⌝⦄ Policy.accepts c p r ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  refine triple_of_ok ?_ True.intro
  unfold Policy.accepts
  exact ok_bind (process_ok (D := D) h) fun _ _ => ok_pure _

/-! ## Generated routes, aggregates, static routes, announcements -/

theorem activate_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {g : GeneratedRoute}
    (hdef : ∀ n, g.generationPolicy = some n → (c.routingPolicies.find? n).isSome = true)
    (cs : Array Route) : Ok (g.activate c cs) := by
  have hP := process_total D
  unfold GeneratedRoute.activate
  cases hg : g.generationPolicy with
  | none => exact ok_pure _
  | some name =>
    have hd := hdef name hg
    cases hp : c.routingPolicies.find? name with
    | none => rw [hp] at hd; cases hd
    | some pol =>
      have hpol := hc name pol hp
      refine ok_of_triple ?_
      mvcgen [hP]
      invariants
      · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
          (onReturn := fun _ _ => ⌜True⌝) (onExcept := ExceptConds.false)
      all_goals (try simp +zetaDelta only [])
      all_goals simp_all

theorem filterM_total {α : Type} (xs : Array α) (f : α → EvalM Bool) :
    ⦃⌜∀ y ∈ xs, Ok (f y)⌝⦄ xs.filterM f ⦃⇓ _ => ⌜True⌝⦄ := by
  intro h
  exact triple_of_ok (ok_filterM h) True.intro

theorem callOk_of_bind {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {o : Option String} {p : RoutingPolicy} (h : o.bind c.routingPolicies.find? = some p) :
    callOk c D policyFuel false p = true := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨name, _, h⟩ := h
  exact hc name p h

theorem aggregateRoutes_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    (p : BgpProcess) (cur : Array Route) (main : Rib) : Ok (Bgp.aggregateRoutes c p cur main) := by
  have hP := process_total D
  have hA := accepts_total D
  refine ok_of_triple ?_
  mvcgen [Bgp.aggregateRoutes, hP, hA]
  invariants
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  all_goals (try simp +zetaDelta only [])
  all_goals first
    | (simp_all; done)
    | exact callOk_of_bind hc ‹_›

theorem resolveStaticNextHopIp_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    {v : Vrf} (hres : ∀ n, v.resolutionPolicy = some n → (c.routingPolicies.find? n).isSome = true)
    (rib : Rib) (ip : Ip) (recursive : Bool) :
    Ok (resolveStaticNextHopIp c v rib ip recursive) := by
  have hR : ∀ r, Ok (resolutionAllowed c v r) := by
    intro r
    unfold resolutionAllowed
    split
    · exact ok_pure _
    · rename_i name hv
      split
      · rename_i pol hp; exact accepts_ok hc hp r
      · rename_i hp; have := hres name hv; simp_all
  refine ok_of_triple ?_
  mvcgen [resolveStaticNextHopIp, Rib.longestPrefixMatch, filterM_total]
  invariants
  · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
      (onReturn := fun _ _ => ⌜True⌝) (onExcept := ExceptConds.false)
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr ⟨_, rfl, trivial⟩
    | (simp; done)
    | (intro y _
       split
       · exact ok_pure _
       · split
         · exact ok_pure _
         · split
           · exact ok_pure _
           · exact hR y)

theorem announcementRoute_ok {c : Configuration} {D : Array String} (hc : PoliciesOk c D)
    (p : BgpProcess) (a : Announcement) : Ok (Bgp.announcementRoute c p a) := by
  have hP := process_total D
  refine ok_of_triple ?_
  mvcgen [Bgp.announcementRoute, hP]
  all_goals (try simp +zetaDelta only [])
  all_goals first
    | (simp_all; done)
    | exact callOk_of_bind hc ‹_›

/-! ## A router's update -/

end LeanBatfish.NF2


namespace LeanBatfish.NF2.Model

open Std.Do Policy.NF LeanBatfish.Model
open Policy hiding Good aplOk apmOk apm_ok asListOk asOk asPathInput_ok asValue callOk cmOk community_ok csOk csmOk csm_ok defaultNames defaultOk evalAdmin_ok evalAsList_ok evalAs_ok evalLong_ok evalNextHop_ok evalOk execOk liftEval_ok liftEval_spec longOk mapM_evalAs nextHopOk ok_allM ok_anyM ok_filterM ok_list_allM ok_list_anyM ok_list_foldlM ok_list_forIn ok_list_mapM ok_mapM ok_pure ok_sound permits_ok process_ok regexFind_ok regexOk seqOk setsDefault staticOk stmtsOk triple_ok wp_apply  Ok ok_bind

theorem collect_ok {α β : Type} {xs : List α} {f : α → EvalM (Array β)}
    (h : ∀ x ∈ xs, Ok (f x)) : Ok (Router.collect xs f) := by
  induction xs with
  | nil => exact ok_pure _
  | cons x xs ih =>
    simp only [Router.collect]
    exact ok_bind (h x (by simp)) fun _ _ =>
      ok_bind (ih fun y hy => h y (by simp [hy])) fun _ _ => ok_pure _

theorem ok_ret_toArray {β : Type} {m : EvalM (Option β)} (h : Ok m) :
    Ok (do return (← m).toArray : EvalM (Array β)) :=
  ok_bind h fun _ _ => ok_pure _

/-- The attribute policy of a generated route of router `k`, as exports look it up. -/
def attrPolicyOf (k : Router) (g : Route) : Option RoutingPolicy :=
  (k.vrf.generatedRoutes.find? (·.network == g.network)).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

theorem attrPolicyOf_ok {k : Router} {D : Array String} (hc : PoliciesOk k.config D)
    (g : Route) (pol : RoutingPolicy) (h : attrPolicyOf k g = some pol) :
    callOk k.config D policyFuel false pol = true := by
  simp only [attrPolicyOf, Option.bind_eq_some_iff] at h
  obtain ⟨gr, _, n, _, h⟩ := h
  exact hc n pol h

/-- What a router needs for its exports over session `s` not to fail. -/
structure ExportsOk (k : Router) (D : Array String) (s : Bgp.Session) : Prop where
  policies : PoliciesOk k.config D
  exportDefined : (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true
  noAddPath : s.additionalPaths = false
  generation : ∀ g ∈ s.localEnd.peer.generatedRoutes, ∀ n, g.generationPolicy = some n →
    (k.config.routingPolicies.find? n).isSome = true

theorem exportPairs_ok {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOk k D s)
    (ks : RouterState) : Ok (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · rename_i p _
    refine ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bind (exportRoute_ok h.policies h.exportDefined r) fun _ _ => ok_pure _
      · exact ok_pure _
    · dsimp only
      split
      · exact ok_bind (ok_pure _) fun _ _ => ok_pure _
      · refine ok_bind (collect_ok fun r _ => ?_) fun _ _ => ok_pure _
        split
        · exact ok_pure _
        · exact ok_bind (exportMainRibRoute_ok (attr := attrPolicyOf k) h.policies h.exportDefined
            (attrPolicyOf_ok h.policies) r) fun _ _ => ok_pure _
  · exact ok_pure _

theorem exports_ok {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOk k D s)
    (ks : RouterState) : Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    refine ok_bind (exportPairs_ok h ks) fun pairs _ => ?_
    refine ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [h.noAddPath, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    · refine ok_bind (collect_ok fun g hg => ?_) fun gens _ => ok_pure _
      refine ok_bind (activate_ok h.policies (h.generation g (Array.mem_toList_iff.mp hg)) _)
        fun ogr _ => ?_
      cases ogr with
      | none => exact ok_pure _
      | some gr =>
        simp only []
        exact ok_bind (fromGenerated_ok (fun pol hp => callOk_of_bind h.policies hp) _ _)
          fun b _ => ok_bind (exportRoute_ok h.policies h.exportDefined b) fun _ _ => ok_pure _
  · exact ok_pure _

theorem mem_dedupInto' {sent extra : Array Route} {y : Route}
    (h : y ∈ extra.foldl (fun acc x => if acc.contains x then acc else acc.push x) sent) :
    y ∈ sent ∨ y ∈ extra := by
  rw [← Array.foldl_toList] at h
  rcases mem_foldl_of_step (g := id) (fun acc a x hx => by
      split at hx
      · exact Or.inl hx
      · exact mem_push_step hx) extra.toList sent y h with h | ⟨a, ha, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Array.mem_toList_iff.mp ha)

theorem exportPairs_nextHop {k : Router} {ks : RouterState} {s : Bgp.Session}
    {ps : Array (Route × Route)} (h : k.exportPairs ks s = .ok ps) :
    ∀ q ∈ ps, q.2.nextHopIp?.isSome = true := by
  intro q hq
  unfold Router.exportPairs at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hq
  case h_1 p _ =>
    obtain ⟨fromRib, hrib, h⟩ := ok_bind_inv h
    dsimp only at h
    have hsplit : ∃ fromMain, ps = fromRib ++ fromMain ∧ ∀ q ∈ fromMain, q.2.nextHopIp?.isSome = true := by
      split at h
      · simp [bind, Except.bind, pure, Except.pure] at h
        exact ⟨#[], by simp [h], by simp⟩
      · obtain ⟨fromMain, hm, h⟩ := ok_bind_inv h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        refine ⟨fromMain, h.symm, fun q hq => ?_⟩
        obtain ⟨r, _, ws, hws, hq⟩ := Reasoning.mem_collect hm hq
        split at hws
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
        · obtain ⟨o, ho, hws⟩ := ok_bind_inv hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r' => simp at hq; subst hq; exact exportMainRibRoute_nextHop ho
    obtain ⟨fromMain, rfl, hmain⟩ := hsplit
    rcases Array.mem_append.mp hq with hq | hq
    · obtain ⟨r, _, ws, hws, hq⟩ := Reasoning.mem_collect hrib hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := ok_bind_inv hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r' => simp at hq; subst hq; exact exportRoute_nextHop ho
      · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · exact hmain q hq

/-- What a router sends over a session without additional paths has a next-hop address. -/
theorem exports_nextHop {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false) :
    ∀ y ∈ ys, y.nextHopIp?.isSome = true := by
  intro y hy
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := ok_bind_inv h
    obtain ⟨sent, hsent, h⟩ := ok_bind_inv h
    obtain ⟨gens, hgens, h⟩ := ok_bind_inv h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto' hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := Reasoning.mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      rw [hyr]
      exact exportPairs_nextHop hpairs _ (Array.mem_toList_iff.mp hq)
    · obtain ⟨g, _, zs, hzs, hy⟩ := Reasoning.mem_collect hgens hy
      obtain ⟨ogr, _, hzs⟩ := ok_bind_inv hzs
      cases ogr with
      | none => simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      | some gr =>
        simp only [] at hzs
        obtain ⟨b, _, hzs⟩ := ok_bind_inv hzs
        obtain ⟨o, ho, hzs⟩ := ok_bind_inv hzs
        simp only [pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs
        cases o with
        | none => simp at hy
        | some y' =>
          have hyy : y = y' := by simpa using hy
          rw [hyy]; exact exportRoute_nextHop ho

/-- What a router needs for its update not to fail. `Dof` gives the default policies of each
configuration (`Policy.defaultNames`). -/
structure RouterOk (net : Array Router) (Dof : Configuration → Array String) (r : Router) : Prop where
  policies : PoliciesOk r.config (Dof r.config)
  noOspf : r.ospf = none
  isisFormat : isisFormatOk r.config = true
  isisExport : ∀ pol, r.isisExport = some pol → callOk r.config (Dof r.config) policyFuel false pol = true
  isisLinks : ∀ l ∈ r.isisLinks, ∃ k, net[l.sender]? = some k ∧ isisFormatOk k.config = true
  bgpLinks : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ExportsOk k (Dof k.config) l.session.reverse
  resolution : ∀ n, r.vrf.resolutionPolicy = some n → (r.config.routingPolicies.find? n).isSome = true
  generated : ∀ g ∈ r.vrf.generatedRoutes, ∀ n, g.generationPolicy = some n →
    (r.config.routingPolicies.find? n).isSome = true
  noAddPath : r.addPathSessions = #[]

theorem isisStep_ok {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOk net Dof r) (X : Nat → RouterState) (old : RouterState) :
    Ok (r.isisStep net X old) := by
  unfold Router.isisStep
  split
  · rename_i p _
    refine ok_bind (isisAdmins_ok h.isisFormat) fun admin _ => ?_
    refine ok_bind ?_ fun ext _ => ?_
    · unfold Router.isisOwn
      split
      · exact ok_pure _
      · rename_i pol hpol
        exact collect_ok fun x _ =>
          ok_ret_toArray (isisRedistribute_ok h.isisFormat (h.isisExport pol hpol) x)
    · have hrec : ∀ level, Ok (r.isisReceived net X level admin) := by
        intro level
        refine collect_ok fun l hl => ?_
        obtain ⟨k, hk, hkf⟩ := h.isisLinks l (Array.mem_toList_iff.mp hl)
        simp only []
        split
        all_goals first
          | exact ok_pure _
          | (rw [hk]
             simp only []
             split
             all_goals first
               | exact ok_pure _
               | exact ok_bind (isisAdmins_ok hkf) fun _ _ => ok_pure _)
      exact ok_bind (hrec _) fun _ _ => ok_bind (hrec _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem bgpStep_ok {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOk net Dof r) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok (r.bgpStep net X old oldMain input) := by
  unfold Router.bgpStep
  split
  · rename_i p _
    refine ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro nm _
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind r.config.routingPolicies.find? with
      | none => exact ok_pure _
      | some pol =>
        exact collect_ok fun x _ =>
          ok_ret_toArray (redistribute_ok (callOk_of_bind h.policies hpol) _ x)
    refine ok_bind (collect_ok fun a _ => ok_ret_toArray (announcementRoute_ok h.policies p a))
      fun _ _ => ?_
    refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hke⟩ := h.bgpLinks l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      refine ok_bind (exports_ok hke _) fun xs hxs => ?_
      refine collect_ok fun x hx => ok_ret_toArray (importRoute_ok h.policies ?_)
      exact exports_nextHop hxs hke.noAddPath x (Array.mem_toList_iff.mp hx)
    refine ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      all_goals first
        | exact ok_pure _
        | exact ok_ret_toArray (importRoute_ok h.policies hx)
    refine ok_bind (aggregateRoutes_ok h.policies _ _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pure _

theorem activeStatics_ok {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOk net Dof r) (main : Rib) : Ok (r.activeStatics main) := by
  unfold Router.activeStatics
  refine collect_ok fun st _ => ?_
  dsimp only
  split
  all_goals first
    | exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    | exact ok_bind (resolveStaticNextHopIp_ok h.policies h.resolution _ _ _) fun _ _ =>
        ok_bind (ok_pure _) fun _ _ => ok_pure _

theorem generated_ok {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOk net Dof r) (main : Array Route) : Ok (r.generated main) := by
  unfold Router.generated
  split
  all_goals first
    | exact ok_pure _
    | exact collect_ok fun g hg =>
        ok_ret_toArray (activate_ok h.policies (h.generated g (Array.mem_toList_iff.mp hg)) _)

/-- **A router's update never fails** when the router passes the checks and every route
announced to it has a next-hop address. -/
theorem step_ok {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    (h : RouterOk net Dof r) (X : Nat → RouterState) {input : Input}
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) : Ok (r.step net X input) := by
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, h.noOspf]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (isisStep_ok h X _) fun _ _ => ?_
  refine ok_bind (bgpStep_ok h X _ _ hin) fun _ _ => ?_
  refine ok_bind (activeStatics_ok h _) fun _ _ => ?_
  refine ok_bind (generated_ok h _) fun _ _ => ?_
  refine ok_bind (by rw [h.noAddPath]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [h.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

/-! ## The check, computed -/

def exportsOkB (k : Router) (D : Array String) (s : Bgp.Session) : Bool :=
  policiesOkB k.config D && (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome &&
    !s.additionalPaths &&
    s.localEnd.peer.generatedRoutes.all fun g => match g.generationPolicy with
      | some n => (k.config.routingPolicies.find? n).isSome
      | none => true

theorem exportsOk_of {k : Router} {D : Array String} {s : Bgp.Session}
    (h : exportsOkB k D s = true) : ExportsOk k D s := by
  simp only [exportsOkB, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
  obtain ⟨⟨⟨hp, hd⟩, ha⟩, hg⟩ := h
  refine ⟨policiesOk_of hp, hd, ha, fun g hgm n hn => ?_⟩
  have := hg g hgm
  rw [hn] at this
  exact this

/-- The checks of `RouterOk`, computed, with the default policies of `Policy.defaultNames`. -/
def Network.routerOkB (N : Network) (r : Router) : Bool :=
  policiesOkB r.config (defaultNames r.config) && r.ospf.isNone && isisFormatOk r.config &&
  (match r.isisExport with
    | some pol => callOk r.config (defaultNames r.config) policyFuel false pol
    | none => true) &&
  r.isisLinks.all (fun l => match N.routers[l.sender]? with
    | some k => isisFormatOk k.config
    | none => false) &&
  r.bgpLinks.all (fun l => match N.routers[l.sender]? with
    | some k => exportsOkB k (defaultNames k.config) l.session.reverse
    | none => false) &&
  (match r.vrf.resolutionPolicy with
    | some n => (r.config.routingPolicies.find? n).isSome
    | none => true) &&
  r.vrf.generatedRoutes.all (fun g => match g.generationPolicy with
    | some n => (r.config.routingPolicies.find? n).isSome
    | none => true) &&
  r.addPathSessions.isEmpty

theorem routerOk_of {N : Network} {r : Router} (h : Network.routerOkB N r = true) :
    RouterOk N.routers (fun c => defaultNames c) r := by
  simp only [Network.routerOkB, Bool.and_eq_true, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, ho⟩, hf⟩, he⟩, hil⟩, hbl⟩, hres⟩, hgen⟩, hadd⟩ := h
  refine ⟨policiesOk_of hp, ho, hf, ?_, ?_, ?_, ?_, ?_, hadd⟩
  · intro pol hpol; rw [hpol] at he; exact he
  · intro l hl
    have := hil l hl
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this
  · intro l hl
    have := hbl l hl
    split at this
    · exact ⟨_, ‹_›, exportsOk_of this⟩
    · cases this
  · intro n hn; rw [hn] at hres; exact hres
  · intro g hg n hn; have := hgen g hg; rw [hn] at this; exact this

/-- Every router of the network passes `routerOkB`. -/
def Network.stepCheck (N : Network) : Bool := N.routers.all (Network.routerOkB N)

/-- **Updates never fail.** If the network passes `stepCheck`, a router's update, from any
states and an input whose routes have next-hop addresses, is the result of its step. -/
theorem update_ok (N : Network) (hc : Network.stepCheck N = true) (i : Fin N.size) (Y : N.system.States)
    (x : Input) (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st := by
  have hr : Network.routerOkB N N.routers[i] = true := by
    simp only [Network.stepCheck, Array.all_eq_true'] at hc
    exact hc _ (Array.getElem_mem _)
  obtain ⟨st, hst⟩ := step_ok (routerOk_of hr) (N.states Y) hx
  refine ⟨st, hst, ?_⟩
  show N.routers[i].update N.routers (N.states Y) x = st
  unfold Router.update
  rw [hst]

end LeanBatfish.NF2.Model


