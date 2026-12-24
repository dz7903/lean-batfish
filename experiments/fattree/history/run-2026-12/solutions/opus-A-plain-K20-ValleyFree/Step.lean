import experiments.fattree.runs.trial.Routes

/-! The invariant: every best route for the destination follows a walk back to `e0`. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning
attribute [local irreducible] FatTree.Plain.K20.network
set_option linter.unusedSimpArgs false

def Inv (i : Nat) (x : RouterState) : Prop :=
  ∀ y ∈ x.bgpBest, y.network = FatTree.dst → Walk i y.asPath.toList

theorem segAs_single (a : Nat) : segAs (AsSet.single a) = some a := rfl

theorem asPath_of_bgp {z : Route} {b : BgpAttrs} (h : z.bgp = some b) : z.asPath = b.asPath := by
  simp [Route.asPath, h]

/-- A learned candidate's AS path. -/
theorem learned_walk {i : Nat} (hi : i < 500) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) {x z : Route}
    (h : LearnedFrom i l x z) (hx : Walk l.sender x.asPath.toList) : Walk i z.asPath.toList := by
  obtain ⟨b, hb, _, _, _, _, hpath, _⟩ := h.bgp
  rw [asPath_of_bgp hb, hpath]
  simp only [Array.toList_append, List.cons_append, List.nil_append]
  exact ⟨l, hl, segAs_single _, hx⟩

/-- Every candidate for the destination follows a walk, when the routers it reads do. -/
theorem cand_walk {i : Nat} (hi : i < 500) {p : BgpProcess} (hp : (rt i).bgp = some p)
    {X : Nat → RouterState} (hX : ∀ k, Inv k (X k)) {old : RouterState} {oldMain : Rib}
    {cands : Array Route}
    (h : (rt i).bgpCandidates network.routers p X old oldMain #[] = .ok cands) {y : Route}
    (hy : y ∈ cands) (hyd : y.network = FatTree.dst) : Walk i y.asPath.toList := by
  rcases cand_dst hi hp h hy hyd with ⟨he, hpath, _, _⟩ | ⟨l, hl, xs, hxs, x, hx, hz⟩
  · rw [hpath]; exact he
  · have lf := linkFacts hi hl
    obtain ⟨x', hx', hexp⟩ := exports_from hxs lf.addp lf.krib lf.gen hx
    have hlearn := learned_of hi hl hexp hz
    have hx'd : x'.network = FatTree.dst := by rw [← hlearn.network]; exact hyd
    exact learned_walk hi hl hlearn (hX _ x' hx' hx'd)

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ k : Fin network.size, Inv k.val (Y k)) :
    ∀ k, Inv k (network.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · intro y hy; simp at hy

theorem update_inv (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) :
    Inv i.val (network.system.update i Y #[]) := by
  have hi : i.val < 500 := size_eq ▸ i.isLt
  have rf := routerFacts hi
  show Inv i.val (network.routers[i.val].update network.routers (network.states Y) #[])
  rw [rt_eq]
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨p, hp, _⟩ := rf.bgp
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
    intro y hy hyd
    have hy' : y ∈ cands := mem_selectBgp (Or.inr (by rw [← hsel]; exact hy))
    exact cand_walk hi hp (states_inv hY) (by rw [rf.index] at hc; exact hc) hy' hyd
  · rw [rf.index]; exact states_inv hY i.val

end FatTree.Plain.K20.Sol
