import experiments.fattree.runs.trial.Defs

/-!
# The import of the WAN's announcements at the cores, by the solver

The cores' `FROM-WAN` matches community-list ACLs, which the staged resolver does not handle, so
these conditions run the policy interpreter on the import (`importRoute_eq2`), unroll the ACLs
(`CommunitySetMatchExpr.eval.eq_9`), and hand what is left to the solver. The session is a
variable with the few values the import reads, so that nothing evaluates the network.

* `wan_ok_i`: importing any announcement never fails;
* `wan_deliver_i`: an announcement of an external prefix in good order gives a route of the
  core's interface, with the announcing peer as next hop.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

theorem importRoute_eq2 (c : Configuration) (s : Bgp.Session) (e : Route) :
    Bgp.importRoute c s e =
      match e.bgp with
      | none => pure none
      | some attrs =>
        if Bgp.AsPath.containsAs attrs.asPath s.localAs then pure none
        else match e.nextHopIp? with
          | none => throw "received a BGP route without a next-hop IP"
          | some nhip =>
            match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
            | none => pure (some (Staged.importBase (.of s) e attrs nhip))
            | some policy =>
              Policy.process (Bgp.policyContext c s .in e) policy (Staged.importBase (.of s) e attrs nhip) >>=
                fun o => pure (if o.accepted then some o.output else none) := by
  rw [LeanBatfish.Staged.importRoute_eq]
  cases e.bgp with
  | none => rfl
  | some attrs =>
    simp only []
    split
    · rfl
    · cases e.nextHopIp? with
      | none => rfl
      | some nhip =>
        simp only []
        cases s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
        | none => rfl
        | some policy =>
          simp only []
          cases Policy.process _ _ _ <;> rfl

theorem lit_contains (x y : Community) : (⟨[x]⟩ : Array Community).contains y = decide (y = x) := by
  have : (⟨[x]⟩ : Array Community) = #[x] := rfl
  rw [this, Bool.eq_iff_iff, Array.contains_iff_mem]
  simp

/-- The prefix list `FABRIC` of the cores. -/
def fabricList : RouteFilterList := { name := "FABRIC", lines := #[{ action := LineAction.permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 }, lengthRange := { lo := 8, hi := 32 } }, { action := LineAction.permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 }, lengthRange := { lo := 12, hi := 32 } }, { action := LineAction.permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 }, lengthRange := { lo := 10, hi := 32 } }, { action := LineAction.permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 }, lengthRange := { lo := 15, hi := 32 } }] }

set_option maxHeartbeats 0 in
theorem wan_ok_8 (s : Bgp.Session) (hA : s.localAs = 4200100000)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100000, remoteIp := ⟨3323068417⟩, admin := 20, rrClient := false })
    (q : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip) :
    Triple (Bgp.importRoute (cfg 8) s (FatTree.announcement ip q asPath comms med origin)) True
      (fun _ => True) (fun _ => False) := by
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure]
  vcgen

set_option maxHeartbeats 0 in
theorem wan_deliver_8 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (s : Bgp.Session) (hA : s.localAs = 4200100000)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100000, remoteIp := ⟨3323068417⟩, admin := 20, rrClient := false })
    (p : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip)
    (hfab : fabricList.permits p = false)
    (hne : (b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8) = true)
    (h1 : comms.contains (.standard 4260036609) = false) (h2 : comms.contains (.standard 4259840001) = false)
    (h3 : comms.contains Bgp.noExport = false) (h4 : comms.contains Bgp.noAdvertise = false)
    (ht : Ten b1 b2 b3 b4 b5 b6 b7 b8 comms) (hx : NoAggrAs asPath) (hy : NoEdgeAs asPath)
    (ho : Bgp.AsPath.containsAs asPath 4200100000 = false) :
    Triple (Bgp.importRoute (cfg 8) s (FatTree.announcement ip p asPath comms med origin)) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [Ten, NoAggrAs, NoEdgeAs] at ht hx hy
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure, ← fabricList.eq_def, hfab, ho, h1, h2]
  vcgen
  all_goals try simp only [Option.some.injEq, reduceCtorEq, CoreB, Ten, NoAggrAs, NoEdgeAs,
    exists_eq_left', true_and] at *
  all_goals try simp only [transfer_simp, CommunitySet.contains_ofArray, Array.contains_append] at *
  all_goals try simp (config := { decide := true }) only [lit_contains, Bool.or_false, Bool.or_true] at *
  all_goals crush

set_option maxHeartbeats 0 in
theorem wan_ok_9 (s : Bgp.Session) (hA : s.localAs = 4200100001)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100001, remoteIp := ⟨3323068419⟩, admin := 20, rrClient := false })
    (q : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip) :
    Triple (Bgp.importRoute (cfg 9) s (FatTree.announcement ip q asPath comms med origin)) True
      (fun _ => True) (fun _ => False) := by
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure]
  vcgen

set_option maxHeartbeats 0 in
theorem wan_deliver_9 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (s : Bgp.Session) (hA : s.localAs = 4200100001)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100001, remoteIp := ⟨3323068419⟩, admin := 20, rrClient := false })
    (p : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip)
    (hfab : fabricList.permits p = false)
    (hne : (b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8) = true)
    (h1 : comms.contains (.standard 4260036609) = false) (h2 : comms.contains (.standard 4259840001) = false)
    (h3 : comms.contains Bgp.noExport = false) (h4 : comms.contains Bgp.noAdvertise = false)
    (ht : Ten b1 b2 b3 b4 b5 b6 b7 b8 comms) (hx : NoAggrAs asPath) (hy : NoEdgeAs asPath)
    (ho : Bgp.AsPath.containsAs asPath 4200100001 = false) :
    Triple (Bgp.importRoute (cfg 9) s (FatTree.announcement ip p asPath comms med origin)) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [Ten, NoAggrAs, NoEdgeAs] at ht hx hy
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure, ← fabricList.eq_def, hfab, ho, h1, h2]
  vcgen
  all_goals try simp only [Option.some.injEq, reduceCtorEq, CoreB, Ten, NoAggrAs, NoEdgeAs,
    exists_eq_left', true_and] at *
  all_goals try simp only [transfer_simp, CommunitySet.contains_ofArray, Array.contains_append] at *
  all_goals try simp (config := { decide := true }) only [lit_contains, Bool.or_false, Bool.or_true] at *
  all_goals crush

set_option maxHeartbeats 0 in
theorem wan_ok_10 (s : Bgp.Session) (hA : s.localAs = 4200100002)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100002, remoteIp := ⟨3323068421⟩, admin := 20, rrClient := false })
    (q : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip) :
    Triple (Bgp.importRoute (cfg 10) s (FatTree.announcement ip q asPath comms med origin)) True
      (fun _ => True) (fun _ => False) := by
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure]
  vcgen

set_option maxHeartbeats 0 in
theorem wan_deliver_10 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (s : Bgp.Session) (hA : s.localAs = 4200100002)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100002, remoteIp := ⟨3323068421⟩, admin := 20, rrClient := false })
    (p : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip)
    (hfab : fabricList.permits p = false)
    (hne : (b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8) = true)
    (h1 : comms.contains (.standard 4260036609) = false) (h2 : comms.contains (.standard 4259840001) = false)
    (h3 : comms.contains Bgp.noExport = false) (h4 : comms.contains Bgp.noAdvertise = false)
    (ht : Ten b1 b2 b3 b4 b5 b6 b7 b8 comms) (hx : NoAggrAs asPath) (hy : NoEdgeAs asPath)
    (ho : Bgp.AsPath.containsAs asPath 4200100002 = false) :
    Triple (Bgp.importRoute (cfg 10) s (FatTree.announcement ip p asPath comms med origin)) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [Ten, NoAggrAs, NoEdgeAs] at ht hx hy
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure, ← fabricList.eq_def, hfab, ho, h1, h2]
  vcgen
  all_goals try simp only [Option.some.injEq, reduceCtorEq, CoreB, Ten, NoAggrAs, NoEdgeAs,
    exists_eq_left', true_and] at *
  all_goals try simp only [transfer_simp, CommunitySet.contains_ofArray, Array.contains_append] at *
  all_goals try simp (config := { decide := true }) only [lit_contains, Bool.or_false, Bool.or_true] at *
  all_goals crush

set_option maxHeartbeats 0 in
theorem wan_ok_11 (s : Bgp.Session) (hA : s.localAs = 4200100003)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100003, remoteIp := ⟨3323068423⟩, admin := 20, rrClient := false })
    (q : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip) :
    Triple (Bgp.importRoute (cfg 11) s (FatTree.announcement ip q asPath comms med origin)) True
      (fun _ => True) (fun _ => False) := by
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure]
  vcgen

set_option maxHeartbeats 0 in
theorem wan_deliver_11 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (s : Bgp.Session) (hA : s.localAs = 4200100003)
    (hP : s.localEnd.af.importPolicy = some "FROM-WAN")
    (hI : Staged.ImportInfo.of s = { isEbgp := true, localAs := 4200100003, remoteIp := ⟨3323068423⟩, admin := 20, rrClient := false })
    (p : Prefix) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType) (ip : Ip)
    (hfab : fabricList.permits p = false)
    (hne : (b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8) = true)
    (h1 : comms.contains (.standard 4260036609) = false) (h2 : comms.contains (.standard 4259840001) = false)
    (h3 : comms.contains Bgp.noExport = false) (h4 : comms.contains Bgp.noAdvertise = false)
    (ht : Ten b1 b2 b3 b4 b5 b6 b7 b8 comms) (hx : NoAggrAs asPath) (hy : NoEdgeAs asPath)
    (ho : Bgp.AsPath.containsAs asPath 4200100003 = false) :
    Triple (Bgp.importRoute (cfg 11) s (FatTree.announcement ip p asPath comms med origin)) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [Ten, NoAggrAs, NoEdgeAs] at ht hx hy
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
  rw [importRoute_eq2, hA, hP, hI]
  simp only [FatTree.announcement, Route.nextHopIp?, Option.bind_some, cfg]
  simp only [reduceClosed]
  simp only [Staged.importBase]
  simp only [Bgp.policyContext, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed]
  simp only [CommunitySetMatchExpr.eval.eq_9, transfer_simp, policy_unfold, ↓reduceIte, reduceClosed,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, map_pure, ← fabricList.eq_def, hfab, ho, h1, h2]
  vcgen
  all_goals try simp only [Option.some.injEq, reduceCtorEq, CoreB, Ten, NoAggrAs, NoEdgeAs,
    exists_eq_left', true_and] at *
  all_goals try simp only [transfer_simp, CommunitySet.contains_ofArray, Array.contains_append] at *
  all_goals try simp (config := { decide := true }) only [lit_contains, Bool.or_false, Bool.or_true] at *
  all_goals crush

end FatTree.Exits.K4.Trial
