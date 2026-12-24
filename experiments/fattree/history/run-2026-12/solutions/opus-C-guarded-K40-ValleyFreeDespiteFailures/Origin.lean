import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates

`edge0_0` originates the destination by redistribution from its main RIB (Cisco's `network`
statement), through a routing policy whose residual program (`Torig`, checked by computation on
the configuration) sets the weight and the origin and accepts what is not a BGP route. The
solver proves what the residual gives: the originated route is in `edge0_0`'s interface, was
originated by `edge0_0` and is kept out of the main RIB (`origin_fits`), and the connected route
of the destination is originated (`origin_some`).
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Policy Std.WP

/-- The residual of `edge0_0`'s redistribution policy, for a route of the destination. -/
def Torig : Tree Bool :=
  Tree.act (Act.setWeight 32768)
    (Tree.ite (Cond.protocolIn #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp])
      (Tree.ret false) (Tree.act (Act.setOrigin OriginType.igp) (Tree.ret true)))

/-- The context of a redistribution policy, for a route of the destination. -/
def ciOrig (c : Configuration) : CtxInfo :=
  { config := c, useOutputAttributes := useOutputAttributesFor c, outputKind := .bgp
    net := some FatTree.dst }

/-- What `edge0_0` originates, by its interface. -/
def Q0 (z : Route) : Prop :=
  P 0 z ∧ z.nonRouting = true ∧ z.bgp.map (·.receivedFrom) = some .self

set_option maxHeartbeats 0 in
theorem origin_vc (b x : Route) (mech : OriginMechanism) (hb : b = { Bgp.fromMainRib x ⟨2886730148⟩
      x.nextHopIp? 20 .bgp mech with nonRouting := true }) :
    Torig.vcAcc x b Q0 True (fun _ => True) := by
  subst hb
  simp only [Torig, Tree.vcAcc, Tree.vc, Cond.holds, Act.apply, Bgp.fromMainRib, Q0, P, DOWN,
    Advertisable, Route.isBgpRoute, Route.asPath, Route.communities, Route.modifyBgp,
    Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, ↓reduceIte,
    Bool.false_eq_true, AsPath.render_nil, CommunitySet.contains_empty, Option.isSome_some, Bool.true_and,
    Bool.not_false, false_implies, true_and, and_true, implies_true]

  all_goals crush

set_option maxHeartbeats 0 in
theorem origin_some_vc (b x : Route) (mech : OriginMechanism) (hp : x.protocol = .connected)
    (hb : b = { Bgp.fromMainRib x ⟨2886730148⟩ x.nextHopIp? 20 .bgp mech with nonRouting := true }) :
    Torig.vcAcc x b (fun _ => True) False (fun _ => False) := by
  subst hb
  simp only [Torig, Tree.vcAcc, Tree.vc, Cond.holds, Act.apply, hp, ↓reduceIte]
  exact ⟨fun h => absurd h (by native_decide), fun _ => trivial⟩

theorem redistribute_ctx (c : Configuration) (x : Route) :
    ({ config := c, original := x, useOutputAttributes := useOutputAttributesFor c,
       outputKind := .bgp } : Context) = (ciOrig c).ctx x := rfl

/-- **What `edge0_0` originates** is in its interface, originated by it, and kept out of the
main RIB. -/
theorem origin_fits {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x z : Route} (hres : resolvePolicy (ciOrig c) pol = Torig)
    (hrid : p.routerId = ⟨2886730148⟩) (hadm : p.ebgpAdminCost = 20)
    (hn : x.network = FatTree.dst) (h : Bgp.redistribute c p pol mech x = .ok (some z)) : Q0 z := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    have hv := process_vc (ci := ciOrig c) (policy := pol) (orig := x)
      (out := { Bgp.fromMainRib x p.routerId x.nextHopIp? p.ebgpAdminCost .bgp mech with
        nonRouting := true }) (Qacc := Q0) (Qrej := True) (E := fun _ => True)
      (fun q hq => by simp [ciOrig] at hq; rw [hn, hq])
      (by rw [hres, hrid, hadm]; exact origin_vc _ x mech rfl)
    rw [← redistribute_ctx, ho] at hv
    simp only [Staged.Holds] at hv
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · rename_i hacc
      simp only [Option.some.injEq] at h
      subst h
      simpa [hacc] using hv
    · cases h

/-- **`edge0_0` originates the destination** from its connected route. -/
theorem origin_some {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x : Route} (hres : resolvePolicy (ciOrig c) pol = Torig)
    (hrid : p.routerId = ⟨2886730148⟩) (hadm : p.ebgpAdminCost = 20)
    (hn : x.network = FatTree.dst) (hp : x.protocol = .connected) (hb : x.bgp = none)
    (hg : x.generated = false) : ∃ z, Bgp.redistribute c p pol mech x = .ok (some z) := by
  have hv := process_vc (ci := ciOrig c) (policy := pol) (orig := x)
    (out := { Bgp.fromMainRib x p.routerId x.nextHopIp? p.ebgpAdminCost .bgp mech with
      nonRouting := true }) (Qacc := fun _ => True) (Qrej := False) (E := fun _ => False)
    (fun q hq => by simp [ciOrig] at hq; rw [hn, hq])
    (by rw [hres, hrid, hadm]; exact origin_some_vc _ x mech hp rfl)
  rw [← redistribute_ctx] at hv
  unfold Bgp.redistribute
  have hnb : x.isBgpRoute = false := by simp [Route.isBgpRoute, hb]
  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  generalize process _ pol _ = res at hv ⊢
  cases res with
  | error e => exact hv.elim
  | ok o =>
    simp only [Staged.Holds] at hv
    split at hv
    · rename_i hacc
      exact ⟨o.output, by simp [bind, Except.bind, pure, Except.pure, hacc]⟩
    · exact hv.elim

end VF40
