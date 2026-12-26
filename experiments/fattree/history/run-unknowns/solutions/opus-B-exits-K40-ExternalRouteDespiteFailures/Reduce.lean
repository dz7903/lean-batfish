import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.CertCheck

/-!
# The challenge, from facts about single BGP sessions

`Facts` (the local verification conditions of the CB-graph, `Graph.lean`) built from the
router-level lemmas of `Inv.lean` and `Live.lean`, for any notion `Good` of good routes that
the BGP sessions respect (`SessionFacts`). What remains for the challenge is `SessionFacts`
and the computed checks of `Checks`.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] network

/-- An open link, as `op` checks it: the representative route passes. -/
def OpenL (S : List Nat) (v : Fin n) (l : BgpLink) : Prop :=
  ∃ h : l.sender < n, passes S ⟨l.sender, h⟩ v l = true

theorem open_of_op {S : List Nat} {u v : Fin n} (h : op S u v = true) :
    ∃ l ∈ network.routers[v].bgpLinks, l.sender = u.val ∧ OpenL S v l := by
  simp only [op, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨l, hl, hs, hp⟩ := h
  refine ⟨l, hl, hs, hs ▸ u.isLt, ?_⟩
  have : (⟨l.sender, hs ▸ u.isLt⟩ : Fin n) = u := Fin.ext hs
  rw [this]; exact hp

/-- What the BGP sessions must do with good routes for `p`. -/
structure SessionFacts (p : Prefix) (S : List Nat) (W : List (Fin n))
    (Good : Fin n → Route → Prop) : Prop where
  transfer : TransferOk network p Good
  wan : WanOk network p S W Good
  bgp : GoodBgp network Good
  nr : GoodNR network Good
  transferLive : TransferLive network p Good (OpenL S)
  wanLive : WanLive network p S W Good
  req : ∀ v r, Good v r → (communitiesOf r).contains externalTag = true ∧ ForTenants S r

/-- The computed checks on the network (each evaluates to `true`). -/
structure Checks (p : Prefix) : Prop where
  step : stepCheck' network = true
  fwd : ∀ v : Fin n, fwdRouterB network.routers[v] = true
  conn : connCheck network = true
  hasBgp : ∀ v : Fin n, network.routers[v].bgp.isSome = true
  index : ∀ v : Fin n, network.routers[v].index = v.val
  multipath : ∀ v : Fin n, ∀ bp, network.routers[v].bgp = some bp →
    (Bgp.ribSettings bp).multipath = false
  base : BaseOk network p

/-- The local facts of the CB-graph, from the session facts and the checks. -/
def facts (p : Prefix) (S : List Nat) (W : List (Fin n)) (Good : Fin n → Route → Prop)
    (hs : SessionFacts p S W Good) (hc : Checks p) : Facts p S W (op S) where
  Inv := InvF network p Good
  Conn := Conn network
  Has := Has network p Good
  inv_empty v := ⟨fun r hr _ => by simp at hr, allFwd_empty⟩
  inv_update v Y x hx hY :=
    ⟨inv_update' network p S W Good hs.transfer hs.wan hs.bgp hc.base hc.step hc.hasBgp hc.index
      v Y x hx (fun w => (hY w).1),
     update_fwd network p S W hc.step hc.fwd v Y x hx (fun w => (hY w).2)⟩
  conn_update v Y x hx hY :=
    conn_update' network p S W hc.step hc.fwd hc.conn v Y x hx (fun w => (hY w).2)
  core_root c hcore hW Y x hx hY hconn :=
    core_root' network p S W Good hs.wanLive hs.nr hc.base hc.step hc.hasBgp hc.index hc.multipath
      c hcore hW Y x hx
      (inv_update' network p S W Good hs.transfer hs.wan hs.bgp hc.base hc.step hc.hasBgp hc.index
        c Y x hx (fun w => (hY w).1)) hconn
  down_edge u v huv Y x hx hY hu hconn := by
    obtain ⟨l, hl, hlu, hopen⟩ := open_of_op huv
    exact down_edge' network p S W Good (OpenL S) hs.transferLive hs.nr hc.base hc.step hc.hasBgp
      hc.index hc.multipath u v l hl hlu hopen Y x hx
      (inv_update' network p S W Good hs.transfer hs.wan hs.bgp hc.base hc.step hc.hasBgp hc.index
        v Y x hx (fun w => (hY w).1)) hu hconn
  edge_selects e st _ _ hhas := by
    obtain ⟨r, hr, hrp, -, -⟩ := hhas
    exact ⟨r, hr, hrp⟩
  inv_req v st hinv r hsel := hs.req v r (hinv.1 r (Or.inr (Or.inl hsel.1)) hsel.2)

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

/-- **The challenge's statement, from the session facts and the computed checks.** -/
theorem external_route_despite_failures_of_sessions (p : Prefix) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 7)
    (Good : Fin network.size → Route → Prop) (hs : Trial.SessionFacts p S W Good)
    (hc : Trial.Checks p) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) :=
  Trial.of_facts (Trial.facts p S W Good hs hc) Trial.noSelfLinks_eq (Trial.pick S)
    (Trial.cert hS hne h2) F hF hk

end FatTree.Exits.K40
