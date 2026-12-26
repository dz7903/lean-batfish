import experiments.fattree.runs.trial.Table
import experiments.fattree.spec.Spec

/-! The import policies of the cores' sessions with the WAN, as residual programs (three
variants, checked against every core by evaluation), and their verification conditions. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Policy Std.WP FatTree

def wanFabric : RouteFilterList := { name := "FABRIC", lines := #[{ action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 }, lengthRange := { lo := 8, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 }, lengthRange := { lo := 12, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 }, lengthRange := { lo := 10, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 }, lengthRange := { lo := 15, hi := 32 } }] }

def wanTree1 : Tree Bool := LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.comm false (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4259840001)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4260036609)) (LeanBatfish.Staged.CTest.ff)))) (LeanBatfish.Staged.Tree.ret false) (LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.filterPermits { name := "FABRIC", lines := #[{ action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 }, lengthRange := { lo := 8, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 }, lengthRange := { lo := 12, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 }, lengthRange := { lo := 10, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 }, lengthRange := { lo := 15, hi := 32 } }] }) (LeanBatfish.Staged.Tree.ret false) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setLocalPref 90) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setMetric 10) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setComm false (LeanBatfish.Staged.CSet.union (LeanBatfish.Staged.CSet.cons (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CSet.cons (LeanBatfish.Staged.CSet.lit #[LeanBatfish.Community.standard 4260036609]) (LeanBatfish.Staged.CSet.nil))))) (LeanBatfish.Staged.Tree.ret true)))))

def wanTree2 : Tree Bool := LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.filterPermits { name := "FABRIC", lines := #[{ action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 }, lengthRange := { lo := 8, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 }, lengthRange := { lo := 12, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 }, lengthRange := { lo := 10, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 }, lengthRange := { lo := 15, hi := 32 } }] }) (LeanBatfish.Staged.Tree.ret false) (LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.comm false (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4259840001)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4260036609)) (LeanBatfish.Staged.CTest.ff)))) (LeanBatfish.Staged.Tree.ret false) (LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.comm false (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393601)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393602)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393603)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393604)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393605)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393606)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393607)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4266393608)) (LeanBatfish.Staged.CTest.ff)))))))))) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setLocalPref 80) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setComm false (LeanBatfish.Staged.CSet.union (LeanBatfish.Staged.CSet.cons (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CSet.cons (LeanBatfish.Staged.CSet.lit #[LeanBatfish.Community.standard 4260036609]) (LeanBatfish.Staged.CSet.nil))))) (LeanBatfish.Staged.Tree.ret true))) (LeanBatfish.Staged.Tree.ret false)))

def wanTree3 : Tree Bool := LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.filterPermits { name := "FABRIC", lines := #[{ action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 }, lengthRange := { lo := 8, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 }, lengthRange := { lo := 12, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 }, lengthRange := { lo := 10, hi := 32 } }, { action := LeanBatfish.LineAction.permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 }, lengthRange := { lo := 15, hi := 32 } }] }) (LeanBatfish.Staged.Tree.ret false) (LeanBatfish.Staged.Tree.ite (LeanBatfish.Staged.Cond.comm false (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4259840001)) (LeanBatfish.Staged.CTest.or (LeanBatfish.Staged.CTest.has (LeanBatfish.Community.standard 4260036609)) (LeanBatfish.Staged.CTest.ff)))) (LeanBatfish.Staged.Tree.ret false) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setLocalPref 80) (LeanBatfish.Staged.Tree.act (LeanBatfish.Staged.Act.setComm false (LeanBatfish.Staged.CSet.union (LeanBatfish.Staged.CSet.cons (LeanBatfish.Staged.CSet.input) (LeanBatfish.Staged.CSet.cons (LeanBatfish.Staged.CSet.lit #[LeanBatfish.Community.standard 4260036609]) (LeanBatfish.Staged.CSet.nil))))) (LeanBatfish.Staged.Tree.ret true))))

def wanTrees : List (Tree Bool) := [wanTree1, wanTree2, wanTree3]

/-- What a core keeps of an announcement with attributes `attrs`. -/
def WanKeepQ (attrs : BgpAttrs) (o : Option Route) : Prop :=
  ∀ z, o = some z → Shape false z ∧
    (∀ t ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat), ∃ a, z.bgp = some a ∧
      a.communities.contains (cTen t) = attrs.communities.contains (cTen t)) ∧
    ∃ a, z.bgp = some a ∧ a.communities.contains Bgp.noExport = attrs.communities.contains Bgp.noExport ∧
      a.communities.contains Bgp.noAdvertise = attrs.communities.contains Bgp.noAdvertise ∧
      a.asPath = attrs.asPath


/-- What a core delivers of an announcement from `nhip`. -/
def WanDelivQ (nhip : Ip) (o : Option Route) : Prop := ∃ z, o = some z ∧ z.nextHop = .ip nhip

/-- An announcement for some tenant. -/
def SomeTenant (cs : CommunitySet) : Prop := ∃ t ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat), cs.contains (cTen t) = true

macro "wan_tac" t:ident : tactic => `(tactic| (
  simp only [SomeTenant, cDown, cExt, cTen, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, or_false, exists_false] at *
  dsimp only [$t:ident, Tree.vcAcc, Tree.vc, Cond.holds, Act.apply, CSet.eval, CTest.holds, PTest.holds, importBase]
  simp only [WanKeepQ, WanDelivQ, Shape, cTen, cDown, cExt, staged_vc, transfer_simp, ↓reduceIte, *]
  all_goals split_vc
  all_goals (try simp only [transfer_simp, staged_vc, LeanBatfish.Smt.reduceClosed, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, Option.some.injEq, forall_eq', exists_eq_left', reduceCtorEq, false_implies,
    implies_true, and_true, *] at *)
  all_goals crush))

theorem wanKeep1 (i : ImportInfo) (e : Route) (attrs : BgpAttrs) (nhip : Ip)
    (hb : e.bgp = some attrs) (hg : e.generated = false) (hn : e.nonRouting = false)
    (hd : attrs.communities.contains cDown = false) (hx : attrs.communities.contains cExt = false) :
    wanTree1.vcAcc e (importBase i e attrs nhip) (fun o => WanKeepQ attrs (some o)) (WanKeepQ attrs none)
      (fun _ => True) := by
  wan_tac wanTree1

theorem wanDeliv1 (i : ImportInfo) (e : Route) (attrs : BgpAttrs) (nhip : Ip)
    (hb : e.bgp = some attrs) (hfab : wanFabric.permits e.network = false)
    (hd : attrs.communities.contains cDown = false) (hx : attrs.communities.contains cExt = false)
    (hs : SomeTenant attrs.communities) :
    wanTree1.vcAcc e (importBase i e attrs nhip) (fun o => WanDelivQ nhip (some o)) (WanDelivQ nhip none)
      (fun _ => False) := by
  simp only [wanFabric] at hfab
  wan_tac wanTree1

theorem wanKeep2 (i : ImportInfo) (e : Route) (attrs : BgpAttrs) (nhip : Ip)
    (hb : e.bgp = some attrs) (hg : e.generated = false) (hn : e.nonRouting = false)
    (hd : attrs.communities.contains cDown = false) (hx : attrs.communities.contains cExt = false) :
    wanTree2.vcAcc e (importBase i e attrs nhip) (fun o => WanKeepQ attrs (some o)) (WanKeepQ attrs none)
      (fun _ => True) := by
  wan_tac wanTree2

theorem wanDeliv2 (i : ImportInfo) (e : Route) (attrs : BgpAttrs) (nhip : Ip)
    (hb : e.bgp = some attrs) (hfab : wanFabric.permits e.network = false)
    (hd : attrs.communities.contains cDown = false) (hx : attrs.communities.contains cExt = false)
    (hs : SomeTenant attrs.communities) :
    wanTree2.vcAcc e (importBase i e attrs nhip) (fun o => WanDelivQ nhip (some o)) (WanDelivQ nhip none)
      (fun _ => False) := by
  simp only [wanFabric] at hfab
  wan_tac wanTree2

theorem wanKeep3 (i : ImportInfo) (e : Route) (attrs : BgpAttrs) (nhip : Ip)
    (hb : e.bgp = some attrs) (hg : e.generated = false) (hn : e.nonRouting = false)
    (hd : attrs.communities.contains cDown = false) (hx : attrs.communities.contains cExt = false) :
    wanTree3.vcAcc e (importBase i e attrs nhip) (fun o => WanKeepQ attrs (some o)) (WanKeepQ attrs none)
      (fun _ => True) := by
  wan_tac wanTree3

theorem wanDeliv3 (i : ImportInfo) (e : Route) (attrs : BgpAttrs) (nhip : Ip)
    (hb : e.bgp = some attrs) (hfab : wanFabric.permits e.network = false)
    (hd : attrs.communities.contains cDown = false) (hx : attrs.communities.contains cExt = false)
    (hs : SomeTenant attrs.communities) :
    wanTree3.vcAcc e (importBase i e attrs nhip) (fun o => WanDelivQ nhip (some o)) (WanDelivQ nhip none)
      (fun _ => False) := by
  simp only [wanFabric] at hfab
  wan_tac wanTree3


/-- The cores refuse the fabric's prefixes from the WAN; an external prefix is not one of them. -/
theorem fabric_permits {p : Prefix} (hp : External p) : wanFabric.permits p = false := by
  have h := hp; clear hp
  simp only [External, fabricBlocks, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false,
    forall_eq, Prefix.containsPrefix, Prefix.containsIp, Prefix.make, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  have n8 : netmask 8 = 4278190080 := by decide
  have n12 : netmask 12 = 4293918720 := by decide
  have n10 : netmask 10 = 4290772992 := by decide
  have n15 : netmask 15 = 4294836224 := by decide
  have o1 : (Ip.ofOctets 10 0 0 0).bits = 167772160 := by decide
  have o2 : (Ip.ofOctets 172 16 0 0).bits = 2886729728 := by decide
  have o3 : (Ip.ofOctets 100 64 0 0).bits = 1681915904 := by decide
  have o4 : (Ip.ofOctets 198 18 0 0).bits = 3323068416 := by decide
  rw [n8, n12, n10, n15, o1, o2, o3, o4] at h
  have hnone : wanFabric.lines.find? (fun line => line.ipWildcard.containsIp p.addr &&
      line.lengthRange.contains p.len) = none := by
    rw [Array.find?_eq_none]
    intro line hline
    simp only [wanFabric, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hline
    obtain ⟨⟨x⟩, ⟨n, hn⟩⟩ := p
    simp only [Fin.le_def] at h
    simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
    rcases hline with rfl | rfl | rfl | rfl <;> simp only [] <;> intro hx hlen <;> revert h hx <;>
      simp only [ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_or, UInt32.toBitVec_and] <;>
      generalize x.toBitVec = y <;> intro h hx <;> crush
  simp [RouteFilterList.permits, hnone]

end FatTree.Exits.K40.Sol
