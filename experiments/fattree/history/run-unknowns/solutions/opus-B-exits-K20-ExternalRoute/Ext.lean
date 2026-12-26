import experiments.fattree.runs.trial.Facts

/-!
# The prefix is outside the fabric

An external prefix is in no route-filter list of the routers (`netLike`), and no base route of a
router is for it (`base_ne`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model FatTree

theorem UInt32.and_of_or_eq (a b m n : UInt32) (h : (a ||| m) = (b ||| m)) (hmn : (m &&& n) = 0) :
    (a &&& n) = (b &&& n) := by
  apply UInt32.toBitVec_inj.mp
  have h1 := congrArg UInt32.toBitVec h
  have h2 := congrArg UInt32.toBitVec hmn
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_zero] at *
  ext i hi
  have e1 := congrArg (·.getLsbD i) h1
  have e2 := congrArg (·.getLsbD i) h2
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero] at *
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
    cases hm : m.toBitVec.getLsbD i <;> cases hn : n.toBitVec.getLsbD i <;> simp_all

theorem inside_contains {line : RouteFilterLine} {blk : Prefix} (h : insideB line blk = true)
    {n : Prefix} (hm : NetRange.mem ⟨line.ipWildcard, line.lengthRange⟩ n = true) :
    blk.containsPrefix n = true := by
  simp only [insideB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlen, hmask⟩, hip⟩ := h
  simp only [NetRange.mem, IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hm
  obtain ⟨hw, hlo, -⟩ := hm
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨by omega, ?_⟩
  rw [UInt32.and_of_or_eq _ _ _ _ hw hmask, hip]

variable {N : Network}

theorem permits_false {p : Prefix} (hp : External p) {lst : RouteFilterList}
    (hl : ∀ line ∈ lst.lines, line.action != .permit || fabricBlocks.any (insideB line) = true) :
    lst.permits p = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨rg, hrg, hmem⟩ := RouteFilterList.permits_bound h
  simp only [RouteFilterList.permitRanges, List.mem_map, List.mem_filter, beq_iff_eq] at hrg
  obtain ⟨line, ⟨hline, hperm⟩, rfl⟩ := hrg
  have := hl line (Array.mem_toList_iff.mp hline)
  simp only [hperm, bne_self_eq_false, Bool.false_or] at this
  obtain ⟨blk, hblk, hin⟩ := List.any_eq_true.mp this
  have := inside_contains hin hmem
  rw [hp blk hblk] at this
  cases this

/-- What `routerOk` says. -/
structure RouterFacts (N : Network) (v : Nat) : Prop where
  idx : N.routers[v]!.index = v
  ann : N.routers[v]!.announcements = #[]
  stat : N.routers[v]!.conditionalStatics = #[]
  gen : N.routers[v]!.vrf.generatedRoutes = #[]
  ospf : N.routers[v]!.ospf = none
  isis : N.routers[v]!.isis = none
  bgp : ∃ bp, N.routers[v]!.bgp = some bp ∧ bp.aggregates = #[]
  uoa : Policy.useOutputAttributesFor N.routers[v]!.config = false
  base : baseOk N v = true
  rfl : rflOk N v = true
  conn : connOk N v = true
  ext : tierOf N v = 2 ∨ N.routers[v]!.externalPeers = #[]
  extAll : ∀ e ∈ N.routers[v]!.externalPeers, impOk Mc N.routers[v]!.config e.2 = true ∧
    4200000000 ≤ e.2.localAs
  links : ∀ l ∈ N.routers[v]!.bgpLinks, linkOk N v l = true
  fwd : fwdRouterB N.routers[v]! = true

theorem routerFacts {v : Nat} (h : routerOk N v = true) : RouterFacts N v := by
  unfold routerOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Bool.not_eq_true', Bool.or_eq_true, Array.all_eq_true', decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, h12, h13, h14, h15⟩
  revert h7
  cases N.routers[v]!.bgp with
  | none => intro h; cases h
  | some bp => intro h; exact ⟨bp, rfl, by simpa using h⟩

theorem routerFacts_of {v : Nat} (hr : routersOk N = true) (hv : v < N.size) : RouterFacts N v :=
  routerFacts (List.all_eq_true.mp hr v (List.mem_range.mpr hv))

theorem netLike {p : Prefix} (hp : External p) (hr : routersOk N = true) : NetLike N p := by
  intro w name lst h
  by_cases hw : w < N.size
  · have hrfl := (routerFacts_of hr hw).rfl
    simp only [rflOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Array.all_eq_true'] at hrfl
    unfold NameMap.find? at h
    obtain ⟨⟨n, l⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
    have := hrfl (n, l) (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hfind))
    rw [this.1, permits_false hp this.2]
  · have : N.routers[w]! = default := getElem!_neg N.routers w hw
    rw [this] at h
    cases h

/-- No base route of a router is for an external prefix. -/
theorem base_ne {p : Prefix} (hp : External p) {v : Nat} (hf : RouterFacts N v) {y : Route}
    (hy : y ∈ N.routers[v]!.base) : y.network ≠ p := by
  intro he
  have := Array.all_eq_true'.mp hf.base y hy
  obtain ⟨blk, hblk, hc⟩ := List.any_eq_true.mp this
  rw [he, hp blk hblk] at hc
  cases hc

end FatTree.Trial
