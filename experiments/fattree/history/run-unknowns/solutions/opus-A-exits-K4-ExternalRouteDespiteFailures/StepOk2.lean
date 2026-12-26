import experiments.fattree.runs.trial.Ok2
import experiments.fattree.runs.trial.Safety

/-! # Updates of the fat tree never fail -/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Bgp

set_option linter.unusedSimpArgs false

theorem forIn_ok {α β : Type} {f : α → β → EvalM (ForInStep β)} (h : ∀ a b, Ok (f a b)) :
    ∀ (xs : List α) (init : β), Ok (forIn xs init f) := by
  intro xs
  induction xs with
  | nil => intro init; exact ⟨init, rfl⟩
  | cons x xs ih =>
    intro init
    rw [List.forIn_cons]
    refine ok_bind (h x init) fun s _ => ?_
    cases s with
    | done b => exact ⟨b, rfl⟩
    | yield b => exact ih b

theorem ok_map {α β : Type} {m : EvalM α} (g : α → β) (h : Ok m) : Ok (g <$> m) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨g a, by rw [ha]; rfl⟩

theorem aggregateRoutes_empty (c : Configuration) (p : BgpProcess) (cur : Array Route) (main : Rib)
    (h : p.aggregates = #[]) : Ok (Bgp.aggregateRoutes c p cur main) := by
  unfold Bgp.aggregateRoutes
  simp [h, Array.forIn_pure_yield_eq_foldl]
  rw [← Array.forIn_toList]
  refine ok_map _ (forIn_ok (fun a b => ?_) _ _)
  split
  · exact ok_pure _
  · split <;> exact ok_pure _

/-- The WAN imports pass `okCall`, the redistribution policies pass `callOk`. -/
def policyCheck (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  let c := r.config
  (r.externalPeers.all fun e => match e.2.localEnd.af.importPolicy.bind c.routingPolicies.find? with
    | some P => okCall c policyFuel P
    | none => false) &&
  (match r.bgp with
    | some p => [p.redistributionPolicy, p.independentNetworkPolicy].all fun name =>
        match name.bind c.routingPolicies.find? with
        | some pol => callOk c (defaultNames c) policyFuel false pol
        | none => true
    | none => false)

theorem policyCheck_all : ∀ i : Fin network.size, policyCheck i = true := by native_decide

theorem exports_ok' {k : Router} {ks : RouterState} {s : Bgp.Session} {kp : BgpProcess}
    (hkp : k.bgp = some kp) (hrib : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {P : RoutingPolicy} (hP : k.config.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    (hok : callOk k.config (defaultNames k.config) policyFuel false P = true) :
    Ok (k.exports ks s) := by
  have hpairs : Ok (k.exportPairs ks s) := by
    unfold Router.exportPairs
    rw [hkp]
    refine ok_bind (collect_ok fun r _ => ?_) fun _ _ => ?_
    · dsimp only
      split
      · obtain ⟨y, hy⟩ := export_ok hP hok (s := s) (x := r)
        rw [hy]; exact ⟨_, rfl⟩
      · exact ok_pure _
    · simp only [hrib, ite_true]; exact ok_pure _
  unfold Router.exports
  rw [hkp]
  refine ok_bind hpairs fun pairs _ => ?_
  refine ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
  · simp only [hadd, Bool.false_eq_true, ite_false]; exact ok_pure _
  · rw [hgen]; exact ⟨_, rfl⟩

theorem import_ok2 {c : Configuration} {s : Bgp.Session} {z : Route} (hnh : z.nextHopIp?.isSome = true)
    (hP : ∀ P, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P →
      ∀ ctx out, ctx.config = c → ∃ o, process ctx P out = .ok o) :
    Ok (importRoute c s z) := by
  unfold importRoute
  cases hb : z.bgp with
  | none => exact ⟨none, rfl⟩
  | some attrs =>
    obtain ⟨ip, hip⟩ := Option.isSome_iff_exists.mp hnh
    simp only [hip]
    split
    · exact ⟨none, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i P hPe
        simp only [bind, Except.bind]
        split
        · rename_i e he
          exfalso
          obtain ⟨o, ho⟩ := hP P hPe (policyContext c s .in z) _ rfl
          rw [ho] at he; cases he
        · exact ⟨_, rfl⟩

theorem polOk_of_callOk {c : Configuration} {P : RoutingPolicy}
    (h : callOk c (defaultNames c) policyFuel false P = true) :
    ∀ ctx out, ctx.config = c → ∃ o, process ctx P out = .ok o := by
  intro ctx out hc; subst hc; exact process_ok h

theorem polOk_of_okCall {c : Configuration} {P : RoutingPolicy} (h : okCall c policyFuel P = true) :
    ∀ ctx out, ctx.config = c → ∃ o, process ctx P out = .ok o := by
  intro ctx out hc; subst hc; exact process_ok' h

theorem bgpStep_ok' (i : Fin network.size) (X : Nat → RouterState) (old : RouterState)
    (oldMain : Rib) {x : Input} (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    Ok (network.routers[i].bgpStep network.routers X old oldMain x) := by
  have Ri := routerFacts i
  have hpc := policyCheck_all i
  obtain ⟨bp, hbp, hagg, _⟩ := Ri.bgp
  simp only [policyCheck, Bool.and_eq_true, Array.all_eq_true', hbp] at hpc
  obtain ⟨hext, hred⟩ := hpc
  unfold Router.bgpStep
  rw [hbp]
  simp only []
  refine ok_bind (collect_ok ?_) fun _ _ => ?_
  · intro nm hnm
    obtain ⟨name, mech⟩ := nm
    simp only []
    cases hpol : name.bind network.routers[i].config.routingPolicies.find? with
    | none => exact ok_pure _
    | some pol =>
      have hcall : callOk network.routers[i].config (defaultNames network.routers[i].config)
          policyFuel false pol = true := by
        simp only [Ri.fromRib, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hnm
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hred
        rcases hnm with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · have := hred.1; rw [hpol] at this; exact this
        · have := hred.2; rw [hpol] at this; exact this
      exact collect_ok fun y _ => ok_ret_toArray (redistribute_ok hcall _ y)
  refine ok_bind (by rw [Ri.noAnn]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
  · have hl' := Array.mem_toList_iff.mp hl
    obtain ⟨hk, F⟩ := linkFacts i hl'
    have Rk := routerFacts ⟨l.sender, hk⟩
    obtain ⟨kp, hkp, _, _⟩ := Rk.bgp
    obtain ⟨P, hP, hPok⟩ := F.exp
    obtain ⟨P', hP', hP'ok⟩ := F.imp
    rw [Array.getElem?_eq_getElem hk]
    simp only []
    refine ok_bind (exports_ok' hkp Rk.fromRib F.noAdd F.noGen hP hPok) fun xs hxs => ?_
    refine collect_ok fun z hz => ok_ret_toArray (import_ok2 ?_ ?_)
    · exact exports_nextHop hxs F.noAdd z (Array.mem_toList_iff.mp hz)
    · intro Q hQ; rw [hP'] at hQ; cases hQ; exact polOk_of_callOk hP'ok
  refine ok_bind (collect_ok ?_) fun _ _ => ?_
  · intro a ha
    obtain ⟨ip, z⟩ := a
    have hz := hx (ip, z) (Array.mem_toList_iff.mp ha)
    simp only []
    split
    · exact ok_pure _
    · rename_i e he
      have he' := Array.mem_of_find?_eq_some he
      have := hext _ he'
      refine ok_ret_toArray (import_ok2 hz ?_)
      intro Q hQ
      rw [hQ] at this
      exact polOk_of_okCall this
  refine ok_bind (aggregateRoutes_empty _ _ _ _ hagg) fun _ _ => ?_
  exact ⟨_, rfl⟩

/-- **Every update of the fat tree succeeds**, from any states, on an input whose routes have
next-hop addresses. -/
theorem step_ok_fat (i : Fin network.size) (X : Nat → RouterState) (x : Input)
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    Ok (network.routers[i].step network.routers X x) := by
  have Ri := routerFacts i
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, Ri.noOspf]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.isisStep, Ri.noIsis]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (bgpStep_ok' i X _ _ hx) fun _ _ => ?_
  refine ok_bind (by unfold Router.activeStatics; rw [Ri.noStat]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by
    have h := Ri.noGen
    unfold Router.generated
    simp only [Fin.getElem_fin] at h ⊢
    simp [h]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by rw [Ri.noAddPath]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [Ri.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

end FatTree.Exits.K4.Trial
