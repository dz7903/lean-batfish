import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Eventually
import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Safe
import LeanBatfishLib.Lemmas.Theory.Dynamics

/-!
# Every branch router reaches an external prefix (4 regions)

**Status: incomplete.** The theorem is reduced, with fully checked glue, to four facts left as
`sorry`. Each is about one route passing through `Bgp.exportRoute` and `Bgp.importRoute`, that is,
through the routers' routing policies:

* `link_good`: each session turns a route the sender may hold (`GoodAt`) into one the receiver
  may hold. Routes going up are refused because they carry `65000:1`. Routes going down keep
  the external tag, class and service, and gain the sender's AS;
* `wan_good`: a gateway turns an in-order WAN announcement of `p` into a route it may hold;
* `wan_open`: a gateway imports every in-order announcement of `p` from its WAN peer;
* `branch_chain`: every branch router has a chain of sessions branch ← distribution ← hub ←
  gateway, each of which passes every route for `p` the sender may hold (`LinkOpen`).

`Safe.lean` proves that an update keeps the invariant given `link_good` and `wan_good`.
`Live.lean` proves that a route received over an open session or from the WAN gives the router
an active best route. `Main.lean` proves that updates succeed and resolve next hops.
`Eventually.lean` has the schedule reasoning. See `NOTES.md`.
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

namespace Trial

/-- The link from `k` to `i` is open to the routes for `p` of class `t` and service `s`: an update
of `i` that reads a route for `p` at `k` gives `i` one. -/
def Feeds (p : Prefix) (t s : Nat) (i k : Fin network.size) : Prop :=
  ∀ (Y : Fin network.size → RouterState) x, Announced network p t s i x →
    (∀ j, Inv p t s j (Y j)) → MainOk i (Y i) → HasRoute p (Y k) →
    HasRoute p (network.system.update i Y x)

section
variable (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
include hp hd hd1 hd4 ht1 ht4 hs1 hs3

/-! ## The facts about single routes (not proved) -/

theorem link_good (i : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[i].bgpLinks) :
    LinkGood p t s i l := by
  sorry

theorem wan_good (g : Fin network.size) : WanGood p t s g := by
  sorry

theorem safe_update (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Announced network p t s i x) (hY : ∀ k, Inv p t s k (Y k)) :
    ∀ r, (r ∈ (network.system.update i Y x).bgp ∨ r ∈ (network.system.update i Y x).bgpBest ∨
      r ∈ (network.system.update i Y x).main) → r.network = p → GoodAt t s i r :=
  safe_of_transfers hp (fun i l hl => link_good p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 i l hl)
    (wan_good p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3) i Y x hx hY

theorem wan_open (g : Fin network.size) (hg : IsGateway network g) : WanOpen p t s g := by
  sorry

theorem branch_chain (b : Fin network.size) (hb : IsBranch network b) :
    ∃ (k1 k2 k3 : Fin network.size) (l1 l2 l3 : BgpLink),
      l1 ∈ network.routers[b].bgpLinks ∧ l1.sender = k1.val ∧ LinkOpen p t s b l1 ∧
      l2 ∈ network.routers[k1].bgpLinks ∧ l2.sender = k2.val ∧ LinkOpen p t s k1 l2 ∧
      l3 ∈ network.routers[k2].bgpLinks ∧ l3.sender = k3.val ∧ LinkOpen p t s k2 l3 ∧
      IsGateway network k3 := by
  sorry

end

/-! ## From single routes to updates, and from updates to runs (proved) -/

theorem announced_ok {p : Prefix} {t s : Nat} {i : Fin network.size} {x : Input}
    (hx : Announced network p t s i x) :
    (∀ a ∈ x, a.2.nextHopIp?.isSome = true) ∧ ∀ a ∈ x, Fwd a.2 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
  · obtain ⟨_, _, _, _, _, h⟩ := hx.1 a ha
    rw [h]
    first | exact (announcement_ok ..).1 | exact (announcement_ok ..).2

theorem inv_update (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
    (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Announced network p t s i x) (hY : ∀ k, Inv p t s k (Y k)) :
    Inv p t s i (network.system.update i Y x) :=
  ⟨(update_main i Y x (announced_ok hx).1 (announced_ok hx).2 fun k => (hY k).1).1,
    safe_update p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 i Y x hx hY⟩

theorem mainOk_update {p : Prefix} {t s : Nat} (i : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Announced network p t s i x)
    (hY : ∀ k, Inv p t s k (Y k)) : MainOk i (network.system.update i Y x) :=
  (update_main i Y x (announced_ok hx).1 (announced_ok hx).2 fun k => (hY k).1).2

theorem feeds_of_link (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
    (i k : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[i].bgpLinks)
    (hlk : l.sender = k.val) (ho : LinkOpen p t s i l) : Feeds p t s i k := by
  intro Y x hx hY hm hk
  obtain ⟨r, ⟨hr, hrp⟩, hact⟩ := hk
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y x (announced_ok hx).1
  have hinv' := inv_update p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 i Y x hx hY
  rw [heq] at hinv' ⊢
  obtain ⟨b, hb, hbn⟩ := best_of_link hst hl hlk ho hm hr hrp hact
    ((hY k).2 r (Or.inr (Or.inl hr)) hrp)
  exact hasRoute_of_best hp hst hb hbn (hinv'.2 b (Or.inr (Or.inl hb)) hbn).1.2.2.2.1

theorem gateway_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
    (g : Fin network.size) (hg : IsGateway network g)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Announced network p t s g x)
    (hY : ∀ k, Inv p t s k (Y k)) (hm : MainOk g (Y g)) :
    HasRoute p (network.system.update g Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok g Y x (announced_ok hx).1
  have hinv' := inv_update p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 g Y x hx hY
  rw [heq] at hinv' ⊢
  obtain ⟨b, hb, hbn⟩ := best_of_wan hst hx hg
    (wan_open p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 g hg) hm
  exact hasRoute_of_best hp hst hb hbn (hinv'.2 b (Or.inr (Or.inl hb)) hbn).1.2.2.2.1

theorem inv_init (p : Prefix) (t s : Nat) (i : Fin network.size) : Inv p t s i (network.init i) := by
  refine ⟨fun y hy => by simp [Network.init, RouterState.routes] at hy, fun r hr => ?_⟩
  simp [Network.init] at hr

theorem live_of_feeds (p : Prefix) (t s : Nat) (ψ : Schedule network.size) (hψ : ψ.Fair)
    (env : network.system.Env)
    (henv : ∀ t' i, Announced network p t s i (env t' i))
    (hinv : ∀ t' i, Inv p t s i (network.system.run ψ env network.init t' i))
    (hmain : ∀ i, ∃ T, ∀ t', T ≤ t' → MainOk i (network.system.run ψ env network.init t' i))
    (i k : Fin network.size) (hf : Feeds p t s i k)
    (hk : ∃ T, ∀ t', T ≤ t' → HasRoute p (network.system.run ψ env network.init t' k)) :
    ∃ T, ∀ t', T ≤ t' → HasRoute p (network.system.run ψ env network.init t' i) := by
  refine Trial.eventually_of_deps network.system ψ hψ env network.init i [i, k]
    (fun j x => (j = i → MainOk i x) ∧ (j = k → HasRoute p x)) (HasRoute p) ?_ ?_
  · intro j _
    obtain ⟨T1, h1⟩ := hmain i
    obtain ⟨T2, h2⟩ := hk
    refine ⟨max T1 T2, fun t' ht => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · subst hj; exact h1 t' (Nat.le_trans (Nat.le_max_left _ _) ht)
    · subst hj; exact h2 t' (Nat.le_trans (Nat.le_max_right _ _) ht)
  · intro t' hdeps
    exact hf _ _ (henv _ _) (fun j => hinv _ j) ((hdeps i (by simp)).1 rfl)
      ((hdeps k (by simp)).2 rfl)

end Trial

open Trial in
theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  intro ψ hψ env henv
  have hinv : ∀ t' i, Inv p t s i (network.system.run ψ env network.init t' i) :=
    System.run_invariant_adm _ _ (fun i => Inv p t s i) _ (inv_init p t s)
      (fun i Y x hx hY => inv_update p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 i Y x hx hY) ψ env henv
  have hmain : ∀ i, ∃ T, ∀ t', T ≤ t' → MainOk i (network.system.run ψ env network.init t' i) :=
    fun i => Trial.eventually_of_deps network.system ψ hψ env network.init i [] (fun _ _ => True)
      (MainOk i) (fun _ h => by simp at h) fun t' _ => mainOk_update i _ _ (henv _ _) (fun k => hinv _ k)
  have hgw : ∀ g, IsGateway network g →
      ∃ T, ∀ t', T ≤ t' → HasRoute p (network.system.run ψ env network.init t' g) := by
    intro g hg
    refine Trial.eventually_of_deps network.system ψ hψ env network.init g [g]
      (fun _ x => MainOk g x) (HasRoute p) (fun k hk => ?_) fun t' hdeps => ?_
    · simp only [List.mem_singleton] at hk; subst hk; exact hmain k
    · exact gateway_route p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 g hg _ _ (henv _ _) (fun j => hinv _ j) (hdeps g (by simp))
  have hlive := live_of_feeds p t s ψ hψ env henv hinv hmain
  have hbr : ∀ b, ∃ T, ∀ t', T ≤ t' → IsBranch network b →
      HasRoute p (network.system.run ψ env network.init t' b) := by
    intro b
    by_cases hb : IsBranch network b
    · obtain ⟨k1, k2, k3, l1, l2, l3, hl1, hs1', ho1, hl2, hs2', ho2, hl3, hs3', ho3, hg⟩ :=
        branch_chain p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3 b hb
      have feeds := feeds_of_link p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3
      obtain ⟨T, hT⟩ := hlive b k1 (feeds b k1 l1 hl1 hs1' ho1)
        (hlive k1 k2 (feeds k1 k2 l2 hl2 hs2' ho2) (hlive k2 k3 (feeds k2 k3 l3 hl3 hs3' ho3) (hgw k3 hg)))
      exact ⟨T, fun t' ht _ => hT t' ht⟩
    · exact ⟨0, fun _ _ h => absurd h hb⟩
  obtain ⟨T, hT⟩ := Trial.bound_fin _ hbr
  refine ⟨T, fun t' ht => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · obtain ⟨r, hr, _⟩ := hT i t' ht hi
    exact ⟨r, hr⟩
  · obtain ⟨⟨h1, h2, h3, _⟩, _⟩ := (hinv t' i).2 r (Or.inr (Or.inl hr.1)) hr.2
    exact ⟨h1, h2, h3⟩

end Company.Policies.K4
