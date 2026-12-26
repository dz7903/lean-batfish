import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Generic steps of the proof, for any network

Stated for any `N`, with the facts about the fat tree as hypotheses, so that no term indexes
the concrete network with a proof (which makes the elaborator unfold it).
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem states_keeps {N : Network} {block : Prefix → Bool} {P : Nat → Route → Prop}
    {Y : Fin N.size → RouterState} (hY : ∀ w : Fin N.size, KeepsBlockP block (P w.val) (Y w))
    (k : Nat) : KeepsBlockP block (P k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact keepsBlockP_empty

theorem getElem_some {N : Network} (v : Fin N.size) : N.routers[v.val]? = some N.routers[v] := by
  simp

/-- The block of the prefix `p`. -/
def blk (p : Prefix) : Prefix → Bool := fun q => q == p

/-- The checks on a router's structure that do not mention routes of the prefix: no OSPF or
IS-IS, no conditional statics, generated routes, announcements or aggregates, base routes in
the fabric's blocks, and sessions without add-path or routes generated for the neighbor. -/
def routerStructB (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => true) &&
  r.base.all (fun y => fabricBlocks.any (·.containsPrefix y.network)) &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty)

theorem all_empty {α : Type} {xs : Array α} (h : xs.isEmpty = true) (f : α → Bool) :
    xs.all f = true := by
  rw [Array.isEmpty_iff] at h; subst h; simp

/-- **The conditions on one router**, from its structure, the conditions on its BGP sessions
(`send`) and on its peers outside the network (`external`). -/
theorem router_generic {N : Network} {p : Prefix} (hp : External p) {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop} (r : Router)
    (hbgp : ∀ x, P r.index x → x.isBgpRoute = true)
    (hs : routerStructB r = true)
    (hext : ∀ ip s, (ip, s) ∈ r.externalPeers → ∀ x, M r.index ip x → InBlock (blk p) x →
      FitsOptP (blk p) (P r.index) (Bgp.importRoute r.config s x))
    (hsend : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock (blk p) x →
      SendFitsP (blk p) (P r.index) k l.session.reverse r.config l.session x) :
    BlockRouterP N (blk p) P M r := by
  simp only [routerStructB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hospf, hisis⟩, hol⟩, hil⟩, hcs⟩, hgen⟩, hloc⟩, hl1⟩, hl2⟩, hann⟩, hagg⟩,
    hbase⟩, hlinks⟩ := hs
  refine ⟨?_, all_empty hcs _, all_empty hgen _, all_empty hloc _, all_empty hl1 _,
    all_empty hl2 _, ?_, ?_, ?_⟩
  · intro y hy hin
    exfalso
    simp only [Array.all_eq_true'] at hbase
    obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp (hbase y hy)
    have hyp : y.network = p := by simpa [InBlock, blk] using hin
    rw [hyp, hp q hq] at hc
    cases hc
  · simp [OspfOwnP, hospf]
  · simp [IsisOwnP, hisis]
  · refine ⟨all_empty hann _, ?_, ?_, hext, ?_, ?_, hsend⟩
    · intro q hq
      rw [hq] at hagg
      exact all_empty hagg _
    · intro q _ name mech _ pol _ x hx _ y hy
      rw [redistribute_bgp (hbgp x hx)] at hy
      cases hy
    · intro l hl k _
      simp only [Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at hlinks
      exact (hlinks l hl).1
    · intro l hl k _
      simp only [Array.all_eq_true', Bool.and_eq_true] at hlinks
      exact all_empty (hlinks l hl).2 _

/-- **Updates keep the invariant**, from the conditions on each router. An update that fails
keeps the router's state. -/
theorem upd_generic {N : Network} {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop} {Adm : Fin N.size → Input → Prop}
    (hidx : ∀ (i : Nat) (r : Router), N.routers[i]? = some r → r.index = i)
    (hnoigp : ∀ (i : Nat) (r : Router), N.routers[i]? = some r → r.ospfLinks = #[] ∧ r.isisLinks = #[])
    (hrouter : ∀ (i : Nat) (r : Router), N.routers[i]? = some r → BlockRouterP N block P M r)
    (hin : ∀ v x, Adm v x → ∀ a ∈ x, InBlock block a.2 → M v.val a.1 a.2) :
    ∀ v Y x, Adm v x → (∀ w : Fin N.size, KeepsBlockP block (P w.val) (Y w)) →
      KeepsBlockP block (P v.val) (N.system.update v Y x) := by
  intro v Y x hx hY
  have hr := getElem_some v
  have hi := hidx _ _ hr
  show KeepsBlockP block (P v.val) (N.routers[v].update N.routers (N.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    have := step_blockP (P := P) (M := M) hst (hrouter _ _ hr) (by rw [hi]; exact states_keeps hY _)
      (by rw [hi]; exact hin v x hx)
      (by intro l hl; rw [(hnoigp _ _ hr).1] at hl; simp at hl)
      (by intro l hl; rw [(hnoigp _ _ hr).2] at hl; simp at hl)
      (fun l _ => states_keeps hY l.sender)
    rwa [hi] at this
  · rw [hi]; exact states_keeps hY _

end FatTree.Exits.K20.Sol
