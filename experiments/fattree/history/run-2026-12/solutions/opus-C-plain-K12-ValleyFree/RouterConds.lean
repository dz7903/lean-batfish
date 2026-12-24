import experiments.fattree.runs.trial.Invariant

/-! # The conditions on each router (`BlockRouterP`) -/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 1000000 in
/-- **The conditions on each router.** -/
theorem blockRouter (i : Fin network.size) :
    BlockRouterP network blk P M (network.routers[i.val]'i.isLt) := by
  obtain ⟨hidx, hbase, hstat, hgen, hol, hi1, hi2, hospf, hisis, hann, hext, -, -, hbgp, hlinks,
    -⟩ := facts_parts i
  generalize hr : (network.routers[i.val]'i.isLt) = r at *
  have hlinks' := Array.all_eq_true'.mp hlinks
  refine ⟨?_, all_of_isEmpty hstat, all_of_isEmpty hgen, all_of_isEmpty hol, all_of_isEmpty hi1,
    all_of_isEmpty hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    have := Array.all_eq_true'.mp hbase y hy
    rw [hin] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true', beq_iff_eq] at this
    obtain ⟨⟨⟨hb, hg⟩, hm⟩, hρ⟩ := this
    show Iface (role r.index) y
    rw [hidx, hρ]
    exact ⟨fun _ => ⟨hg, hm⟩, fun a ha => by rw [hb] at ha; cases ha⟩
  · unfold OspfOwnP
    rw [Option.isNone_iff_eq_none.mp hospf]
    trivial
  · unfold IsisOwnP
    rw [Option.isNone_iff_eq_none.mp hisis]
    trivial
  · have hlk : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
        l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true ∧ l.sender < network.size := by
      intro l hl
      have := hlinks' l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    obtain ⟨p, hp⟩ : ∃ p, r.bgp = some p := by
      cases h : r.bgp with
      | none => rw [h] at hbgp; cases hbgp
      | some p => exact ⟨p, rfl⟩
    rw [hp] at hbgp
    simp only [Bool.and_eq_true, beq_iff_eq] at hbgp
    refine ⟨all_of_isEmpty hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      rw [hp] at hp'; cases hp'
      exact all_of_isEmpty hbgp.1
    · intro p' hp' name mech hmem pol hpol x hx hin
      rw [hp] at hp'; cases hp'
      rw [hbgp.2] at hmem
      simp only [originList, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- Redistribution: only `edge0_0` holds a route of the block that is not a BGP route.
        intro y hy
        cases hxb : x.isBgpRoute with
        | true =>
          rw [redistribute_bgpRoute hxb] at hy
          cases hy
        | false =>
          have he : role i = .e00 := by
            refine Classical.byContradiction fun hne => ?_
            have := isBgp_of_learned hne (show Iface (role i) x by rw [← hidx]; exact hx)
            rw [this] at hxb; cases hxb
          have hi : i.val = 108 := (role_e00_iff i).mp he
          have hx' : Iface .e00 x := by
            show Iface .e00 x
            have : P r.index x := hx
            rw [hidx] at this
            exact he ▸ this
          have hb : x.bgp = none := by
            cases h : x.bgp with
            | none => rfl
            | some a =>
              have := (hx'.2 a h).1
              simp [Route.isBgpRoute, h, this] at hxb
          obtain ⟨hg, hm⟩ := hx'.1 hb
          have hc : r.config = configAt snapshot 108 := by
            rw [← hr, config_eq i, hi]
          rw [hc] at hpol hy
          simp only [Option.bind_some] at hpol
          rw [polE00_eq] at hpol
          cases hpol
          have hu : Policy.useOutputAttributesFor (configAt snapshot 108) = false := useOutput_e00
          have ht := origin_vc (configAt snapshot 108) p hu x (inBlock_iff.mp hin) hb hg hm
          have hy' := of_triple ht hy y rfl
          intro _
          show Iface (role r.index) y
          rw [hidx, he]
          exact hy'.1
      · simp at hpol
    · intro ip s hmem
      rw [Array.isEmpty_iff.mp hext] at hmem
      simp at hmem
    · intro l hl k _
      exact (hlk l hl).1
    · intro l hl k _
      exact all_of_isEmpty (hlk l hl).2.1
    · intro l hl k hk x hx hin
      subst hr
      rw [hidx] at *
      exact send_ok i hl (hlk l hl).2.2 hk hx hin

end FatTree.Plain.K12.Proof
