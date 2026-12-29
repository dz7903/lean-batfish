import experiments.fattree.runs.trial.MustChecks

/-! # What a core checks of the WAN's announcements: prefix list `FABRIC`, community list `INTERNAL` -/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.CommEval

theorem mask_eq (x a nm : UInt32) (h : (x ||| ~~~nm) = ((a &&& nm) ||| ~~~nm)) : (x &&& nm) = (a &&& nm) := by
  apply UInt32.toBitVec_inj.mp
  have h1 := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e1 := congrArg (·.getLsbD i) h1
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at *
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases ha : a.toBitVec.getLsbD i <;>
    cases hm : nm.toBitVec.getLsbD i <;> simp_all

/-- The lines of a prefix list are blocks of the fabric, with every longer prefix. -/
def pfxOk (l : RouteFilterList) : Bool :=
  l.lines.all fun ln => fabricBlocks.any fun q => ln.ipWildcard == IpWildcard.ofPrefix q &&
    ln.lengthRange.lo == q.len.val && ((q.addr.bits &&& netmask q.len) == q.addr.bits)

theorem pfx_false {l : RouteFilterList} (hl : pfxOk l = true) {p : Prefix} (hp : External p) :
    l.permits p = false := by
  unfold RouteFilterList.permits
  cases hf : l.lines.find? (fun line => line.ipWildcard.containsIp p.addr && line.lengthRange.contains p.len) with
  | none => rfl
  | some ln =>
    exfalso
    have hmem := Array.mem_of_find?_eq_some hf
    have hm := Array.find?_some hf
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hw, hr⟩ := hm
    have := Array.all_eq_true'.mp hl ln hmem
    obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp this
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hwq, hlo⟩, hnorm⟩ := hc
    have hext := hp q hq
    simp only [Prefix.containsPrefix, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hext
    rw [hwq] at hw
    simp only [IpWildcard.containsIp, IpWildcard.ofPrefix, IpWildcard.make, UInt32.not_not, beq_iff_eq] at hw
    have h1 := mask_eq _ _ _ hw
    simp only [SubRange.contains, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hext with h | h
    · exact h (by rw [Fin.le_def]; omega)
    · simp [Prefix.containsIp, h1, hnorm] at h

theorem pfx_all : ((List.finRange network.size).filter (fun i => depth i.val == 0)).all
    (fun i => (network.routers[i].config.routeFilterLists.find? "FABRIC").any pfxOk) = true := by
  native_decide


def isAcl2 (e : CommunitySetMatchExpr) (c1 c2 : Community) : Bool :=
  match e with
  | .acl lines => match lines.toList with
    | [(.permit, .hasCommunity (.is d1)), (.permit, .hasCommunity (.is d2))] => d1 == c1 && d2 == c2
    | _ => false
  | _ => false

theorem eval_acl2 {cfg : Configuration} {n : String} {e : CommunitySetMatchExpr} {c1 c2 : Community}
    (hf : cfg.communitySetMatchExprs.find? n = some e) (he : isAcl2 e c1 c2 = true) (ctx : CommunityContext)
    (hc : ctx.config = cfg) (C : CommunitySet) (h1 : C.contains c1 = false) (h2 : C.contains c2 = false) :
    (CommunitySetMatchExpr.reference n).eval ctx policyFuel C = .ok false := by
  have hfuel : policyFuel = 252 + 1 + 1 + 1 + 1 := rfl
  generalize 252 = k at hfuel
  rw [hfuel]
  cases e with
  | acl lines =>
    rcases lines with ⟨l⟩
    simp only [isAcl2] at he
    split at he
    · rename_i _ d1 d2
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [CommunitySetMatchExpr.eval, hc, hf, CommunityMatchExpr.eval]
      simp [Array.anyM_pure, CommunitySet.contains] at h1 h2 ⊢
      have n1 : ¬∃ (i : Nat) (h : i < C.toArray.size), C.toArray[i] = d1 := by rw [← Array.mem_iff_getElem]; exact h1
      have n2 : ¬∃ (i : Nat) (h : i < C.toArray.size), C.toArray[i] = d2 := by rw [← Array.mem_iff_getElem]; exact h2
      simp only [n1, n2, ite_false]
      rfl
    · cases he
  | _ => simp [isAcl2] at he


theorem wan_lists : (List.finRange network.size).all (fun i => depth i.val != 0 ||
    ((network.routers[i].config.routeFilterLists.find? "FABRIC").any pfxOk &&
     (network.routers[i].config.communitySetMatchExprs.find? "INTERNAL").any (isAcl2 · downTag externalTag) &&
     (network.routers[i].config.asPathAccessLists.find? "FABRIC-AS").isSome)) = true := by
  native_decide

end FatTree.Paths.K4
