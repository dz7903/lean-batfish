import experiments.fattree.runs.trial.Link

/-!
# What the cores do with the WAN's announcements

The cores refuse the fabric's prefixes from the WAN with the prefix list `FABRIC`; a prefix
outside the fabric (`External`) passes it (`fabric_not_permits`, from a check on the list's
lines, `fabricOk`). `wan_good`: what a core imports for the prefix is good at the cores.
`wan_open`: it imports the announcement.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The range `r` lies within the prefix `q`. -/
def rangeIn (r : NetRange) (q : Prefix) : Bool :=
  (netmask q.len &&& r.wild.wildcardMask == 0) &&
  ((r.wild.ip.bits &&& netmask q.len) == q.addr.bits) && decide (q.len.val ≤ r.lens.lo)

theorem contains_of_rangeIn {r : NetRange} {q n : Prefix} (h : rangeIn r q = true)
    (hm : r.mem n = true) : q.containsPrefix n = true := by
  simp only [rangeIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [NetRange.mem, IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hm
  obtain ⟨hx, hl1, hl2⟩ := hm
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨by omega, ?_⟩
  rw [← h2]
  apply UInt32.toBitVec_inj.mp
  have hx := congrArg UInt32.toBitVec hx
  have h1 := congrArg UInt32.toBitVec h1
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_zero] at *
  ext i hi
  have e1 := congrArg (·.getLsbD i) hx
  have e2 := congrArg (·.getLsbD i) h1
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero] at e1 e2
  simp only [BitVec.getElem_and]
  cases hn : n.addr.bits.toBitVec.getLsbD i <;> cases hw : r.wild.ip.bits.toBitVec.getLsbD i <;>
    cases hm1 : (netmask q.len).toBitVec.getLsbD i <;>
    cases hm2 : r.wild.wildcardMask.toBitVec.getLsbD i <;> simp_all

/-- The prefix list `FABRIC` of a configuration permits only prefixes within the fabric's
blocks. -/
def fabricOk (c : Configuration) : Bool :=
  match c.routeFilterLists.find? "FABRIC" with
  | some l => l.permitRanges.all fun r => fabricBlocks.any (rangeIn r)
  | none => false

theorem fabric_not_permits {c : Configuration} (hc : fabricOk c = true) {p : Prefix}
    (hp : External p) :
    ∃ l, c.routeFilterLists.find? "FABRIC" = some l ∧ l.permits p = false := by
  unfold fabricOk at hc
  split at hc
  · rename_i l hl
    refine ⟨l, hl, ?_⟩
    cases hper : l.permits p
    · rfl
    · obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound hper
      simp only [List.all_eq_true, List.any_eq_true] at hc
      obtain ⟨q, hq, hin⟩ := hc r hr
      have := hp q hq
      rw [contains_of_rangeIn hin hm] at this
      cases this
  · cases hc

theorem wanPfx_sound {c : Configuration} (hc : fabricOk c = true) {p : Prefix} (hp : External p) :
    (∀ sp b, wanPfx (.explicit sp) = some b → sp.containsPrefix p = b) ∧
    (∀ name b, wanPfx (.named name) = some b →
      ∃ l, c.routeFilterLists.find? name = some l ∧ l.permits p = b) := by
  refine ⟨fun sp b h => by simp [wanPfx] at h, fun name b h => ?_⟩
  unfold wanPfx at h
  split at h
  · rename_i heq
    simp only [Option.some.injEq] at h
    subst h
    cases heq
    exact fabric_not_permits hc hp
  · cases h

/-- What is known of an announcement in order. -/
theorem sat_wan {S : List Nat} {r : Route} (h : InOrder S r) : Sat (knWan S) r := by
  obtain ⟨hten, hd, he, hx, ha, -⟩ := h
  intro c b hc
  unfold knWan at hc
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact he
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact hd
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact hx
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact ha
  split at hc
  · rename_i t' hf
    have hm := List.mem_of_find?_eq_some hf
    have hc' := List.find?_some hf
    simp only [beq_iff_eq] at hc'
    subst hc'
    simp only [Option.some.injEq] at hc; subst hc
    have h18 : 1 ≤ t' ∧ t' ≤ 8 := by
      have hall : ∀ x ∈ tenantList, 1 ≤ x ∧ x ≤ 8 := by decide
      exact hall t' hm
    have := hten t' h18.1 h18.2
    show (communitiesOf r).contains (tenantTag t') = decide (t' ∈ S)
    by_cases ht : t' ∈ S
    · simpa [ht] using this
    · simpa [ht] using this
  · cases hc


/-- **Safety at the WAN sessions**: what a core imports from an announcement in order is good
at the cores. -/
theorem wan_good {N : Network} {S : List Nat} {v : Fin N.size} {e : Ip × Bgp.Session}
    (hw : wanOk N S v e = true) (hfab : fabricOk N.routers[v].config = true)
    (huse : useOutputAttributesFor N.routers[v].config = false) {p : Prefix} (hp : External p)
    {y z : Route} (hord : InOrder S y) (hyp : y.network = p) (hgen : y.generated = false)
    (hnr : y.nonRouting = false)
    (hz : Bgp.importRoute N.routers[v].config e.2 y = .ok (some z)) :
    Good S 2 z ∧ z.network = p := by
  unfold wanOk at hw
  split at hw
  · cases hw
  · rename_i ipol hipol
    split at hw
    · rename_i A habs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hg, heb⟩, hla⟩ := hw
      have hpf := wanPfx_sound hfab hp
      obtain ⟨-, hf, hc⟩ := import_sound huse hipol (sat_wan hord) habs
        (fun sp b h => by rw [hyp]; exact hpf.1 sp b h)
        (fun name b h => by rw [hyp]; exact hpf.2 name b h) hz
      refine ⟨⟨hf.bgp, by rw [hf.generated, hgen], by rw [hf.protocol, heb]; rfl,
        by rw [hf.nonRouting, hnr], goodKn_sound hg (sat_add (sat_wan hord) hc), ?_⟩,
        by rw [hf.network, hyp]⟩
      rw [hf.asPath]
      intro s hs a ha
      exact Or.inl (hord.2.2.2.2.2 s hs a ha)
    · cases hw

/-- **Progress at the WAN sessions**: a core imports an announcement in order. -/
theorem wan_open {N : Network} {S : List Nat} {v : Fin N.size} {e : Ip × Bgp.Session}
    (hw : wanOk N S v e = true) (hfab : fabricOk N.routers[v].config = true)
    (huse : useOutputAttributesFor N.routers[v].config = false) {p : Prefix} (hp : External p)
    {y : Route} {ip : Ip} (hord : InOrder S y) (hyp : y.network = p) (hb : y.bgp.isSome = true)
    (hn : y.nextHopIp? = some ip) :
    ∃ z, Bgp.importRoute N.routers[v].config e.2 y = .ok (some z) ∧ z.network = p ∧
      z.nextHop = .ip ip := by
  unfold wanOk at hw
  split at hw
  · cases hw
  · rename_i ipol hipol
    split at hw
    · rename_i A habs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hg, heb⟩, hla⟩ := hw
      have hpf := wanPfx_sound hfab hp
      obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
      have hcont : Bgp.AsPath.containsAs y.asPath e.2.localAs = false := by
        apply not_containsAs
        intro s hs a ha hae
        have := hord.2.2.2.2.2 s hs a ha
        subst hae; exact absurd hla (Nat.not_le.mpr this)
      have hc2 : CtxOk ⟨N.routers[v].config, knWan S, wanPfx⟩
          (Bgp.policyContext N.routers[v].config e.2 .in y) :=
        ⟨rfl, huse, rfl, sat_wan hord, fun sp b h => by
          show sp.containsPrefix y.network = b; rw [hyp]; exact hpf.1 sp b h,
          fun name b h => by
          show ∃ l : RouteFilterList, _ ∧ l.permits y.network = b; rw [hyp]; exact hpf.2 name b h⟩
      obtain ⟨z, hz⟩ := import_some hattrs hcont hn (fun pol h => by
        rw [hipol] at h; cases h
        exact Exists.imp (fun out h => h.1) (process_sound hc2 habs (by rfl)
          (by simp [Route.communities, hattrs, Bgp.policyContext])))
      obtain ⟨-, hf, -⟩ := import_sound huse hipol (sat_wan hord) habs
        (fun sp b h => by rw [hyp]; exact hpf.1 sp b h)
        (fun name b h => by rw [hyp]; exact hpf.2 name b h) hz
      exact ⟨z, hz, by rw [hf.network, hyp], hf.nextHop _ hn⟩
    · cases hw

end FatTree.Exits.K40.Sol
