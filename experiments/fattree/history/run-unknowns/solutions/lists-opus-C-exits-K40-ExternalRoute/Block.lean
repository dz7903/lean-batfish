import experiments.fattree.runs.trial.Inv

/-! The conditions of `step_blockP` on every router, and the invariant kept by every update. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree Std.WP LeanBatfish.Smt

attribute [local irreducible] network snapshot

theorem tier_le (h : String) : tierOf h ≤ 2 := by
  unfold tierOf; split <;> (try split) <;> omega

theorem isCoreB_false {j : Nat} (h : tierOf (configAt snapshot j).hostname < 2) : isCoreB j = false := by
  simp only [isCoreB, beq_eq_false_iff_ne]; omega

theorem isCoreB_eq (j : Nat) : isCoreB j = (tierOf (configAt snapshot j).hostname == 2) := rfl

/-- What a neighbor sends of a route in its interface, imported, is in the receiver's. -/
theorem send_fits {p : Prefix} (S : List Nat) (hvc : TableOk) (hvc2 : TableOk2) (i : Fin N.size) (l : BgpLink)
    (hl : l ∈ N.routers[i].bgpLinks) (x : Route) (hx : Pi S l.sender x) :
    SendFitsP (blk p) (Pi S i.val) N.routers[(⟨l.sender, senderOf hl⟩ : Fin N.size)] l.session.reverse
      N.routers[i].config l.session x := by
  have hj := senderOf hl
  have hne := ((facts i).links l hl).2.2.1
  rw [(facts i).config]
  refine sendFitsP_of_bgp (facts ⟨l.sender, hj⟩).config (isBgp_of_shape hx.1.1) ?_
  apply triple_of_match
  have ts2 := tier_le (configAt snapshot l.sender).hostname
  have tr2 := tier_le (configAt snapshot i.val).hostname
  by_cases hup : tierOf (configAt snapshot l.sender).hostname ≤ tierOf (configAt snapshot i.val).hostname
  · -- A link going up carries nothing.
    have hlb : Lbl.up ((if tierOf (configAt snapshot i.val).hostname == 2 then 6 else 0) + l.sender % 6) ∈
        labelsOf l.sender i.val := by simp [labelsOf, hup]
    have hcs : isCoreB l.sender = false := isCoreB_false (by omega)
    have h := holds_of_triple (vc_of (hvc := hvc) hl hlb
      (by have := Nat.mod_lt l.sender (show 6 > 0 by decide); simp only [Lbl.cat]; split <;> omega) x
      (by show Shape true x; have := hx.1.1; rwa [hcs] at this))
    revert h
    cases LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x with
    | ok o =>
      intro h z hz
      simp only [Staged.Holds, KeepPost] at h
      rw [h] at hz; cases hz
    | error m => intro _; trivial
  · -- A link going down keeps the marks and the tenants.
    have hcr : isCoreB i.val = false := isCoreB_false (by omega)
    have hkeep : ∀ t ∈ tenants, Lbl.keep (tierOf (configAt snapshot l.sender).hostname == 2) t
        (decide (t ∈ S)) ∈ labelsOf l.sender i.val := by
      intro t ht
      simp only [labelsOf, hup, ↓reduceIte, List.mem_cons, List.mem_flatMap]
      right
      exact ⟨t, ht, by cases decide (t ∈ S) <;> simp⟩
    have hvcs : ∀ t ∈ tenants, Staged.Holds (LeanBatfish.Smt.transfer (configAt snapshot l.sender)
        (configAt snapshot i.val) l.session x)
        (KeepPost (.keep (tierOf (configAt snapshot l.sender).hostname == 2) t (decide (t ∈ S)))
          l.session.remoteIp)
        (KeepErr (.keep (tierOf (configAt snapshot l.sender).hostname == 2) t (decide (t ∈ S)))) := by
      intro t ht
      refine holds_of_triple (vc_of (hvc := hvc) hl (hkeep t ht) (by simp only [Lbl.cat]; omega) x ?_)
      obtain ⟨a, ha, hat⟩ := hx.1.2 t ht
      exact ⟨by rw [← isCoreB_eq]; exact hx.1.1, a, ha, hat⟩
    have hlb2 : Lbl2.keepX (tierOf (configAt snapshot l.sender).hostname == 2) ∈ labels2Of l.sender i.val := by
      simp [labels2Of, hup]
    have hx2 := holds_of_triple (vc2_of (hvc2 := hvc2) hl hlb2 x ⟨by rw [← isCoreB_eq]; exact hx.1.1,
      hx.2.1, by
        by_cases hc : tierOf (configAt snapshot l.sender).hostname = 2
        · simp only [hc, beq_self_eq_true]; exact hx.2.2.1 (by simp [isCoreB, hc])
        · have h1 : tierOf (configAt snapshot l.sender).hostname = 1 := by omega
          simp only [hc, h1, beq_iff_eq]; exact hx.2.2.2 h1⟩)
    revert hx2
    revert hvcs
    cases LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x with
    | ok o =>
      intro hvcs hx2 z hz
      subst hz
      have h1 := hvcs 1 (by simp [tenants])
      simp only [Staged.Holds, KeepPost] at h1
      simp only [Staged.Holds, XPost] at hx2
      obtain ⟨hmarks, hpath⟩ := hx2 z rfl
      refine ⟨⟨by rw [hcr]; exact (h1 z rfl).1, fun t ht => ?_⟩, hmarks, fun (h : isCoreB i.val = true) => by simp [hcr] at h,
        fun (h : tierOf (configAt snapshot i.val).hostname = 1) => hpath (by first | omega | (simp only [beq_iff_eq]; omega))⟩
      have h := hvcs t ht
      simp only [Staged.Holds, KeepPost] at h
      exact (h z rfl).2
    | error m => intro _ _; trivial

theorem ospfOwn_of_none {block : Prefix → Bool} {P : Route → Prop} {r : Router} (h : r.ospf = none) :
    OspfOwnP block P r := by
  unfold OspfOwnP; rw [h]; trivial

theorem isisOwn_of_none {block : Prefix → Bool} {P : Route → Prop} {r : Router} (h : r.isis = none) :
    IsisOwnP block P r := by
  unfold IsisOwnP; rw [h]; trivial

theorem all_empty_ok {α : Type} {rs : Array α} {f : α → Bool} (h : rs = #[]) :
    rs.all f = true := by
  rw [h]; simp

/-- **The conditions on every router.** -/
theorem blockRouter {p : Prefix} (hp : External p) (S : List Nat) (hvc : TableOk) (hvc2 : TableOk2) (i : Fin N.size) :
    BlockRouterP N (blk p) (Pi S) (Menu S) N.routers[i] := by
  have hidx := (facts i).index
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; exact fitsP_of_outside (base_outside hp i y hy)
  · exact all_empty_ok (facts i).statics
  · exact all_empty_ok (facts i).generated
  · exact all_empty_ok (facts i).ospfLocal
  · exact all_empty_ok (facts i).isisLocal1
  · exact all_empty_ok (facts i).isisLocal2
  · exact ospfOwn_of_none (facts i).ospf
  · exact isisOwn_of_none (facts i).isis
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact all_empty_ok (facts i).announcements
  · intro q hq
    obtain ⟨q', hq', hagg, _⟩ := (facts i).bgp
    rw [hq'] at hq; cases hq; rw [hagg]; simp
  · intro q _ name mech _ pol _ x hx _ y hy
    rw [redistribute_bgp (isBgp_of_shape hx.1.1)] at hy; cases hy
  · intro ip s he x hx _
    rw [hidx] at hx ⊢
    exact wan_keep S i ip s he x hx
  · intro l hl k _
    exact ((facts i).links l hl).2.2.2.1
  · intro l hl k _
    rw [((facts i).links l hl).2.2.2.2]; simp
  · intro l hl k hk x hx _
    have hj := senderOf hl
    have : k = N.routers[(⟨l.sender, hj⟩ : Fin N.size)] := by
      rw [Array.getElem?_eq_getElem hj] at hk; exact (Option.some.inj hk).symm
    subst this
    rw [hidx]
    exact send_fits S hvc hvc2 i l hl x hx

end FatTree.Exits.K40.Sol
