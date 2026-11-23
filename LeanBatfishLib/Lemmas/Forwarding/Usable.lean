import LeanBatfishLib.Lemmas.Model.Blocks
import LeanBatfishLib.Lemmas.Model.StepOk

/-!
# Routes stay usable for forwarding

A route marked `nonForwarding` is skipped when next hops are resolved and when the forwarding
table is built. Only static routes are configured so: routing policies never set the mark,
and every route a router learns or originates either keeps the mark of the route it comes
from or starts without it.

`step_fwd` proves that an update keeps every route usable for forwarding (`AllFwd`) when none
of the router's configured routes is marked (`fwdRouterB`), the routers it reads hold none,
and no peer outside the network announces one. (`LeanBatfishLib.Methods.Forwarding` turns
this into an invariant of every run.)
-/

namespace LeanBatfish.Policy

open Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

abbrev KeepsNF (b : Bool) : Assertion (.arg Context (.arg State (.except String .pure))) :=
  fun _ s => ⌜s.output.nonForwarding = b⌝

abbrev keepsNF (b : Bool) : Frame := fun _ s => s.output.nonForwarding = b

theorem staticStatement_keepsNF (b : Bool) (t : StaticStatementType) :
    ⦃KeepsNF b⦄ staticStatement t ⦃⇓? _ => KeepsNF b⦄ := by
  cases t <;> mvcgen [staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [Route.modifyBgp]

theorem discard_keepsNF {α : Type} (b : Bool) {x : PolicyM α}
    (h : ⦃KeepsNF b⦄ x ⦃⇓? _ => KeepsNF b⦄) : ⦃KeepsNF b⦄ discard x ⦃⇓? _ => KeepsNF b⦄ := by
  have : discard x = (do let _ ← x; pure ()) := by
    simp [discard, Functor.mapConst]; rfl
  rw [this]
  mvcgen [h]

/-- Every part of the interpreter keeps the output route's `nonForwarding` mark. -/
theorem keeps_nonForwarding (b : Bool) : ∀ fuel,
    (∀ stmts, ⦃KeepsNF b⦄ execAll fuel stmts ⦃⇓? _ => KeepsNF b⦄) ∧
    (∀ p, ⦃KeepsNF b⦄ callPolicy fuel p ⦃⇓? _ => KeepsNF b⦄) ∧
    (∀ st, ⦃KeepsNF b⦄ exec fuel st ⦃⇓? _ => KeepsNF b⦄) ∧
    (∀ e, ⦃KeepsNF b⦄ eval fuel e ⦃⇓? _ => KeepsNF b⦄) ∧
    ⦃KeepsNF b⦄ callDefaultPolicy fuel ⦃⇓? _ => KeepsNF b⦄ := by
  have hLong := evalLong_frame (keepsNF b)
  have hAdmin := evalAdmin_frame (keepsNF b)
  have hNextHop := evalNextHop_frame (keepsNF b)
  have hAsList := evalAsList_frame (keepsNF b)
  have hLift : ∀ {α : Type} (x : EvalM α),
      ⦃fun ctx s => ⌜keepsNF b ctx s⌝⦄ liftEval x ⦃⇓? _ ctx s => ⌜keepsNF b ctx s⌝⦄ :=
    fun x => liftEval_frame (keepsNF b) x
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval, callDefaultPolicy]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_, ?_⟩
    · mvcgen [execAll, hExec]
      all_goals first | exact (⇓? _ => KeepsNF b) | skip
      all_goals simp_all +zetaDelta
    · mvcgen [callPolicy, hExec]
      all_goals first | exact (⇓? _ => KeepsNF b) | skip
      all_goals simp_all +zetaDelta
    · cases st <;> mvcgen [exec, hAll, hCall, hEval, staticStatement_keepsNF, write, writeBgp,
        lookupPolicy, hLong, hAdmin, hNextHop, hAsList, communityContext, hLift, readCommunities,
        intermediate]
      all_goals first | exact (⇓? _ => KeepsNF b) | skip
      all_goals simp_all +zetaDelta [Route.modifyBgp]
    · cases e <;> mvcgen [eval, hEval, hCall, hExec, hDef, lookupPolicy, hLong,
        communityContext, hLift, readTag, readMetric, readLocalPreference, readAsPath,
        readCommunities, intermediate, discard_keepsNF, hExec]
      all_goals first | exact (⇓? _ => KeepsNF b) | skip
      all_goals simp_all +zetaDelta
    · mvcgen [callDefaultPolicy, hEval]
      all_goals simp_all +zetaDelta

/-- **Policies never mark a route `nonForwarding`**: the route a policy writes keeps the mark
of the route it started from. -/
theorem process_nonForwarding {ctx : Context} {policy : RoutingPolicy} {output : Route}
    {o : Outcome} (h : process ctx policy output = .ok o) :
    o.output.nonForwarding = output.nonForwarding := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    exact triple_run (P := fun s => s.output.nonForwarding = output.nonForwarding)
      ((keeps_nonForwarding output.nonForwarding policyFuel).2.1 policy) rfl hres

theorem process_nf_spec (ctx : Context) (policy : RoutingPolicy) (output : Route) :
    ⦃⌜True⌝⦄ process ctx policy output
      ⦃⇓? o => ⌜o.output.nonForwarding = output.nonForwarding⌝⦄ :=
  Reasoning.except_spec fun _ h => process_nonForwarding h

end LeanBatfish.Policy

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

/-- The route is usable for forwarding. -/
abbrev Fwd (r : Route) : Prop := r.nonForwarding = false

/-- A step that may produce a route produces a forwarding one. -/
abbrev FwdOpt (o : Option Route) : Prop := ∀ y, o = some y → Fwd y

/-- Closes the goals `mvcgen` leaves about `Fwd` and `FwdOpt`. -/
macro "fwd_close" : tactic => `(tactic| (
  try (intro z hz)
  try split at hz
  try simp only [Option.some.injEq, reduceCtorEq] at hz
  try subst hz
  try split
  all_goals simp_all +zetaDelta [Fwd, FwdOpt, Bgp.postExport, Bgp.fromMainRib, GeneratedRoute.toRoute]))

/-! ## Moving routes -/

theorem preExport_fwd {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    Fwd pre := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  subst h; rfl

theorem exportRoute_fwd {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.exportRoute c s r = .ok (some y)) : Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  mvcgen [Bgp.exportRoute, process_nf_spec]
  all_goals intro y hy
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hy
  all_goals (try subst hy)
  all_goals simp only [Bgp.postExport]
  all_goals first
    | (simp_all; done)
    | (have := preExport_fwd ‹_›; simp_all)

theorem fromGenerated_fwd {c : Configuration} {g : Route} {attr : Option RoutingPolicy}
    {rid : Ip} {nh : NextHop} {y : Route} (h : Bgp.fromGenerated c g attr rid nh = .ok y) :
    Fwd y := by
  refine except_result (Q := Fwd) ?_ h
  mvcgen [Bgp.fromGenerated, process_nf_spec]
  all_goals fwd_close

theorem exportMainRibRoute_fwd {c : Configuration} {s : Bgp.Session} {r y : Route}
    {attr : Route → Option RoutingPolicy} (h : Bgp.exportMainRibRoute c s r attr = .ok (some y)) :
    Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  have hg : ∀ g attr rid nh,
      ⦃⌜True⌝⦄ Bgp.fromGenerated c g attr rid nh ⦃⇓? y => ⌜Fwd y⌝⦄ :=
    fun g attr rid nh => except_spec fun _ h => fromGenerated_fwd h
  mvcgen [Bgp.exportMainRibRoute, process_nf_spec, hg]
  all_goals fwd_close

theorem importRoute_fwd {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) (hr : Fwd r) : Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  mvcgen [Bgp.importRoute, process_nf_spec]
  all_goals fwd_close

theorem redistribute_fwd {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  mvcgen [Bgp.redistribute, process_nf_spec]
  all_goals fwd_close

theorem announcementRoute_fwd {c : Configuration} {p : BgpProcess} {a : Announcement} {y : Route}
    (h : Bgp.announcementRoute c p a = .ok (some y)) : Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  mvcgen [Bgp.announcementRoute, process_nf_spec]
  all_goals fwd_close

theorem activate_fwd {c : Configuration} {g : GeneratedRoute} {cs : Array Route} {y : Route}
    (h : g.activate c cs = .ok (some y)) : Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  mvcgen [GeneratedRoute.activate, process_nf_spec]
  invariants
  · Invariant.withEarlyReturnNewDo (onContinue := fun _ _ => ⌜True⌝)
      (onReturn := fun r _ => ⌜FwdOpt r⌝) (onExcept := ExceptConds.true)
  all_goals fwd_close

theorem isisRedistribute_fwd {c : Configuration} {p : IsisProcess} {pol : RoutingPolicy}
    {r y : Route} (h : Isis.redistribute c p pol r = .ok (some y)) : Fwd y := by
  refine except_result (Q := FwdOpt) ?_ h y rfl
  have hA : ∀ c p, ⦃⌜True⌝⦄ Isis.adminCost c p ⦃⇓? _ => ⌜True⌝⦄ :=
    fun _ _ => except_spec fun _ _ => trivial
  mvcgen [Isis.redistribute, process_nf_spec, hA]
  all_goals fwd_close

theorem aggregateRoutes_fwd {c : Configuration} {p : BgpProcess} {cur : Array Route} {main : Rib}
    {ys : Array Route} (h : Bgp.aggregateRoutes c p cur main = .ok ys) : ∀ y ∈ ys, Fwd y := by
  refine except_result (Q := fun ys => ∀ y ∈ ys, Fwd y) ?_ h
  have hacc : ∀ (c : Configuration) (pol : RoutingPolicy) (r : Route),
      ⦃⌜True⌝⦄ Policy.accepts c pol r ⦃⇓? _ => ⌜True⌝⦄ := fun _ _ _ => except_spec fun _ _ => trivial
  mvcgen [Bgp.aggregateRoutes, process_nf_spec, hacc]
  invariants
  · ⇓? _ => ⌜True⌝
  · ⇓? ⟨_, st⟩ => ⌜∀ y ∈ st.2, Fwd y⌝
  · ⇓? _ => ⌜True⌝
  all_goals (try simp_all +zetaDelta [Fwd])
  all_goals
    intro y hy
    (try simp +zetaDelta only [Array.mem_push] at hy)
    first
      | (rcases hy with hy | rfl <;> simp_all +zetaDelta [Fwd]; done)
      | simp_all +zetaDelta [Fwd]

/-! ## Exports -/

theorem withPathId_fwd {ids : Array (Route × Nat)} {r r' y : Route}
    (h : Router.withPathId ids r r' = .ok y) (h' : Fwd r') : Fwd y := by
  unfold Router.withPathId at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; simpa [Route.modifyBgp] using h'
  · cases h

theorem exportPairs_fwd {k : Router} {ks : RouterState} {s : Bgp.Session}
    {ps : Array (Route × Route)} (h : k.exportPairs ks s = .ok ps) : ∀ q ∈ ps, Fwd q.2 := by
  intro q hq
  unfold Router.exportPairs at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hq
  case h_1 p _ =>
    obtain ⟨fromRib, hrib, h⟩ := ok_bind_inv h
    dsimp only at h
    have hsplit : ∃ fromMain, ps = fromRib ++ fromMain ∧ ∀ q ∈ fromMain, Fwd q.2 := by
      split at h
      · simp [bind, Except.bind, pure, Except.pure] at h
        exact ⟨#[], by simp [h], by simp⟩
      · obtain ⟨fromMain, hm, h⟩ := ok_bind_inv h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        refine ⟨fromMain, h.symm, fun q hq => ?_⟩
        obtain ⟨r, _, ws, hws, hq⟩ := mem_collect hm hq
        split at hws
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
        · obtain ⟨o, ho, hws⟩ := ok_bind_inv hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r' => simp at hq; subst hq; exact exportMainRibRoute_fwd ho
    obtain ⟨fromMain, rfl, hmain⟩ := hsplit
    rcases Array.mem_append.mp hq with hq | hq
    · obtain ⟨r, _, ws, hws, hq⟩ := mem_collect hrib hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := ok_bind_inv hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r' => simp at hq; subst hq; exact exportRoute_fwd ho
      · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · exact hmain q hq

/-- Whatever a router sends is usable for forwarding. -/
theorem exports_fwd {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) : ∀ y ∈ ys, Fwd y := by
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
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      have hr' := exportPairs_fwd hpairs _ (Array.mem_toList_iff.mp hq)
      simp only [] at hzs
      split at hzs
      · obtain ⟨w, hw, hzs⟩ := ok_bind_inv hzs
        simp only [pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs
        have hyw : y = w := by simpa using hy
        rw [hyw]; exact withPathId_fwd hw hr'
      · simp [bind, Except.bind, pure, Except.pure] at hzs
        subst hzs
        have hyr : y = r' := by simpa using hy
        rw [hyr]; exact hr'
    · obtain ⟨g, _, zs, hzs, hy⟩ := mem_collect hgens hy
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
          rw [hyy]; exact exportRoute_fwd ho

/-! ## A router's update -/

/-- Every route the router holds is usable for forwarding. -/
def AllFwd (x : RouterState) : Prop := Every Fwd x.routes

theorem AllFwd.tables {x : RouterState} (h : AllFwd x) :
    Every Fwd x.main ∧ Every Fwd x.bgp ∧ Every Fwd x.bgpBest ∧ Every Fwd x.isisL1 ∧
      Every Fwd x.isisL2 := by
  unfold AllFwd RouterState.routes at h
  simp only [Every.append] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem isisStep_fwd {net : Array Router} {r : Router} {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route} (h : r.isisStep net X old = .ok res)
    (hl1 : Every Fwd r.isisLocal1) (hl2 : Every Fwd r.isisLocal2)
    (hlinks : ∀ l ∈ r.isisLinks, AllFwd (X l.sender)) :
    Every Fwd res.1 ∧ Every Fwd res.2.1 ∧ Every Fwd res.2.2 := by
  unfold Router.isisStep at h
  cases hp : r.isis with
  | none => simp [hp, pure, Except.pure] at h; subst h; simp
  | some p =>
    simp only [hp] at h
    obtain ⟨admin, _, h⟩ := bind_ok h
    obtain ⟨ext, hext, h⟩ := bind_ok h
    obtain ⟨rec1, hrec1, h⟩ := bind_ok h
    obtain ⟨rec2, hrec2, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have he : Every Fwd ext := by
      unfold Router.isisOwn at hext
      split at hext
      · simp [pure, Except.pure] at hext; subst hext; simp
      · intro y hy
        obtain ⟨x, _, ws, hws, hy⟩ := mem_collect hext hy
        exact isisRedistribute_fwd (mem_ret_toArray hws hy)
    have hrec : ∀ {level rs}, r.isisReceived net X level admin = .ok rs → Every Fwd rs := by
      intro level rs hr y hy
      obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hr hy
      have hk := (hlinks l (Array.mem_toList_iff.mp hl)).tables
      simp only [] at hzs
      by_cases hlev : (l.adj.level != level) = true
      · simp [hlev, pure, Except.pure] at hzs; subst hzs; simp at hy
      · simp only [hlev, Bool.false_eq_true, ↓reduceIte] at hzs
        cases hk' : net[l.sender]? with
        | none => simp [hk', throw, throwThe, MonadExceptOf.throw] at hzs
        | some k =>
          simp only [hk'] at hzs
          cases hq : k.isis with
          | none => simp [hq, pure, Except.pure] at hzs; subst hzs; simp at hy
          | some kp =>
            simp only [hq] at hzs
            obtain ⟨_, _, hzs⟩ := bind_ok hzs
            simp only [pure, Except.pure, Except.ok.injEq] at hzs
            subst hzs
            obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
            show x.nonForwarding = false
            unfold Isis.sent at hx
            split at hx
            · exact hk.2.2.2.1 x hx
            · split at hx
              · rcases Array.mem_append.mp hx with hx | hx
                · exact hk.2.2.2.2 x hx
                · obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp hx
                  exact hk.2.2.2.1 w (Array.mem_filter.mp hw).1
              · exact hk.2.2.2.2 x hx
    have h1 := hrec hrec1
    have h2 := hrec hrec2
    have l1 : Every Fwd (Isis.best (r.isisLocal1 ++ (if p.level1 then ext else #[]) ++ rec1)) := by
      every
    have l2 : Every Fwd (Isis.level2Table admin p (r.isisLocal2 ++ (if p.level1 then #[] else ext))
        rec2 (Isis.best (r.isisLocal1 ++ (if p.level1 then ext else #[]) ++ rec1))) := by
      unfold Isis.level2Table
      split <;> every
    refine ⟨l1, l2, ?_⟩
    unfold Isis.mainRibRoutes
    every

theorem bgpStep_fwd {net : Array Router} {r : Router} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {input : Input} {res : Array Route × Array Route}
    (h : r.bgpStep net X old oldMain input = .ok res) (hin : ∀ a ∈ input, Fwd a.2) :
    Every Fwd res.1 ∧ Every Fwd res.2 := by
  unfold Router.bgpStep at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp
  case h_1 p hp =>
    obtain ⟨originated, horig, h⟩ := bind_ok h
    obtain ⟨announced, hannd, h⟩ := bind_ok h
    obtain ⟨received, hrecv, h⟩ := bind_ok h
    obtain ⟨external, hextl, h⟩ := bind_ok h
    obtain ⟨aggs, haggs, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have horig' : Every Fwd originated := by
      intro y hy
      obtain ⟨⟨name, mech⟩, _, zs, hzs, hy⟩ := mem_collect horig hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · obtain ⟨x, _, ws, hws, hy⟩ := mem_collect hzs hy
        exact redistribute_fwd (mem_ret_toArray hws hy)
    have hannd' : Every Fwd announced := by
      intro y hy
      obtain ⟨a, _, zs, hzs, hy⟩ := mem_collect hannd hy
      exact announcementRoute_fwd (mem_ret_toArray hzs hy)
    have hrecv' : Every Fwd received := by
      intro y hy
      obtain ⟨l, _, zs, hzs, hy⟩ := mem_collect hrecv hy
      split at hzs
      · obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact importRoute_fwd (mem_ret_toArray hws hy) (exports_fwd hxs x (Array.mem_toList_iff.mp hx))
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    have hextl' : Every Fwd external := by
      intro y hy
      obtain ⟨⟨ip, x⟩, he, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · exact importRoute_fwd (mem_ret_toArray hzs hy) (hin (ip, x) (Array.mem_toList_iff.mp he))
    have hcands : Every Fwd (evictSameSource (localBest p originated ++
        (announced ++ received ++ external).filter (fun x => match x.nextHop with
          | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
          | _ => true) ++ aggs)) := by
      intro y hy
      have hy := mem_evictSameSource hy
      simp only [Array.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact horig' y (mem_localBest hy)
      · have hy := (Array.mem_filter.mp hy).1
        simp only [Array.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · exact hannd' y hy
        · exact hrecv' y hy
        · exact hextl' y hy
      · exact aggregateRoutes_fwd haggs y hy
    exact ⟨fun y hy => hcands y (mem_selectBgp (Or.inl hy)),
      fun y hy => hcands y (mem_selectBgp (Or.inr hy))⟩

/-- The configured routes of the router are usable for forwarding, and it runs no OSPF. -/
def fwdRouterB (r : Router) : Bool :=
  r.ospf.isNone && (r.base ++ r.conditionalStatics ++ r.isisLocal1 ++ r.isisLocal2).all (!·.nonForwarding)

theorem step_fwd {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hc : fwdRouterB r = true)
    (hlinks : ∀ k, AllFwd (X k)) (hin : ∀ a ∈ input, Fwd a.2) : AllFwd st := by
  simp only [fwdRouterB, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.all_eq_true',
    Array.mem_append, Bool.not_eq_true'] at hc
  obtain ⟨hospf, hcfg⟩ := hc
  have hb : Every Fwd r.base := fun y hy => hcfg y (Or.inl (Or.inl (Or.inl hy)))
  have hs : Every Fwd r.conditionalStatics := fun y hy => hcfg y (Or.inl (Or.inl (Or.inr hy)))
  have hl1 : Every Fwd r.isisLocal1 := fun y hy => hcfg y (Or.inl (Or.inr hy))
  have hl2 : Every Fwd r.isisLocal2 := fun y hy => hcfg y (Or.inr hy)
  unfold Router.step at h
  obtain ⟨⟨oi, oe, e1, e2, om⟩, hospfStep, h⟩ := bind_ok h
  simp only [Router.ospfStep, hospf, pure, Except.pure, Except.ok.injEq] at hospfStep
  simp only [] at h
  obtain ⟨⟨i1, i2, im⟩, hisisStep, h⟩ := bind_ok h
  have hi := isisStep_fwd hisisStep hl1 hl2 (fun l _ => hlinks _)
  simp only [] at h
  obtain ⟨⟨kept, best⟩, hbgpStep, h⟩ := bind_ok h
  have hbg := bgpStep_fwd hbgpStep hin
  simp only [] at h
  obtain ⟨stat, hstat, h⟩ := bind_ok h
  obtain ⟨gens, hgens, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  cases hospfStep
  have hstat' : Every Fwd stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact hs y (Array.mem_toList_iff.mp hx)
  have hgens' : Every Fwd gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, _, zs, hzs, hy⟩ := mem_collect hgens hy
      exact activate_fwd (mem_ret_toArray hzs hy)
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨h4, h5⟩ := hbg
  have hexp : Every Fwd (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) kept best
      | none => #[]) := by
    split
    · exact Every.exposed h4 h5
    · simp
  show Every Fwd (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _)
  simp only [Every.append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨Every.mainRib ?_, by simp⟩, by simp⟩, by simp⟩, by simp⟩, h4⟩, h5⟩, h1⟩, h2⟩
  simp only [Every.append]
  exact ⟨⟨⟨⟨⟨hb, hstat'⟩, hgens'⟩, by simp⟩, h3⟩, Every.filter hexp⟩

end LeanBatfish.Model
