import experiments.fattree.runs.trial.Transfer

/-!
# Facts about the fat tree with 4 pods, checked by computation
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

set_option linter.unusedSimpArgs false

def sessOkB (s : Bgp.Session) : Bool :=
  s.isEbgp && s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity

theorem sessOk_of {s : Bgp.Session} (h : sessOkB s = true) : SessOk s := by
  simp only [sessOkB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A permit line of a route filter list matches only networks of a fabric block. -/
def lineInB (line : RouteFilterLine) (q : Prefix) : Bool :=
  (q.addr.bits &&& netmask q.len == q.addr.bits) && decide (q.len.val ≤ line.lengthRange.lo) &&
    (line.ipWildcard.wildcardMask &&& netmask q.len == 0) &&
    (line.ipWildcard.ip.bits &&& netmask q.len == q.addr.bits)

theorem UInt32.and_of_or (x w wm nm : UInt32) (h : (x ||| wm) = (w ||| wm)) (hm : (wm &&& nm) = 0) :
    (x &&& nm) = (w &&& nm) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  have hm := congrArg UInt32.toBitVec hm
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_zero] at *
  ext i hi
  have e1 := congrArg (·.getLsbD i) h
  have e2 := congrArg (·.getLsbD i) hm
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero] at *
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases hw : w.toBitVec.getLsbD i <;>
    cases hwm : wm.toBitVec.getLsbD i <;> cases hnm : nm.toBitVec.getLsbD i <;> simp_all

theorem lineIn_contains {line : RouteFilterLine} {q n : Prefix} (h : lineInB line q = true)
    (hm : (line.ipWildcard.containsIp n.addr && line.lengthRange.contains n.len) = true) :
    q.containsPrefix n = true := by
  simp only [lineInB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hlen⟩, hwm⟩, hip⟩ := h
  simp only [Bool.and_eq_true, IpWildcard.containsIp, beq_iff_eq, SubRange.contains,
    decide_eq_true_eq] at hm
  obtain ⟨hx, hlo, _⟩ := hm
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨Fin.le_def.mpr (by omega), ?_⟩
  rw [UInt32.and_of_or _ _ _ _ hx hwm, hip]

def rflB (l : RouteFilterList) : Bool :=
  l.lines.all fun line => line.action != .permit || fabricBlocks.any (lineInB line)

theorem permits_false {l : RouteFilterList} (h : rflB l = true) {n : Prefix} (hn : External n) :
    l.permits n = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hf
    have hmem := Array.mem_of_find?_eq_some hf
    have hmatch := Array.find?_some hf
    simp only [rflB, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at h
    rcases h line hmem with h | ⟨q, hq, hin⟩
    · simpa using h
    · have := hn q hq
      rw [lineIn_contains hin hmatch] at this
      cases this
  · rfl

theorem noPfx_of {c : Configuration} (h : c.routeFilterLists.all (fun x => rflB x.2) = true)
    {n : Prefix} (hn : External n) : NoPfx c n := by
  intro name l hl
  simp only [NameMap.find?, Option.map_eq_some_iff] at hl
  obtain ⟨⟨nm, l'⟩, hf, rfl⟩ := hl
  have := Array.all_eq_true'.mp h _ (Array.mem_of_find?_eq_some hf)
  exact (permits_false this hn).symm

/-- The structural facts about a router. -/
def routerB (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.index == i.val &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && r.config.exportBgpFromBgpRib &&
  !useOutputAttributesFor r.config && r.addPathSessions.isEmpty &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.ospfLocal.isEmpty && r.isisLocal1.isEmpty &&
  r.isisLocal2.isEmpty &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && sessOkB l.session &&
    sessOkB l.session.reverse && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    (match N.routers[l.sender]? with
      | some k => k.bgp.isSome && !useOutputAttributesFor k.config &&
          k.config.routeFilterLists.all (fun x => rflB x.2)
      | none => false)) &&
  r.externalPeers.all (fun e => tierOf i.val == 2 && e.2.isEbgp && 4200000000 ≤ e.2.localAs) &&
  r.config.routeFilterLists.all (fun x => rflB x.2)

theorem routerB_all : ∀ i : Fin N.size, routerB i = true := by
  have : allFin.all routerB = true := by native_decide
  intro i
  exact List.all_eq_true.mp this i (List.mem_finRange i)

end FatTree.Sol
