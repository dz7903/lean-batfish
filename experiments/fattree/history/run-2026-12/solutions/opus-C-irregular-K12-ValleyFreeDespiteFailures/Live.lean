import experiments.fattree.runs.trial.Invariant
import experiments.fattree.runs.trial.LiveLemmas
import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the CB-roots and CB-edges

* `conn` (every router, a root that needs nothing): an update puts the router's connected
  routes in its main RIB, so the addresses of its BGP neighbors resolve, and at `edge0_0` the
  destination's connected route is there.
* `sel` at `edge0_0` (a root that needs `conn`): it redistributes its connected route and
  selects a route for the destination.
* `sel` over a link that delivers (an edge that needs the receiver's `conn`): the sender's
  selected route, exported and imported (`deliver_triple`, by the solver), resolves and is a
  candidate, so the receiver selects a route for the destination.

Every route a router selects is a candidate, and every candidate is in the interface
(`cands_fit`, the conditions of `Invariant.lean` with the interface itself as target).
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Irregular.K12.network LeanBatfish.Model.Network.ofSnapshot
  FatTree.Irregular.K12.snapshot LeanBatfish.Staged.configAt role

/-! ## Checks -/

/-- Router `r` has a connected route, of distance 0, for the `/31` of address `ip`. -/
def connFor (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => c.network == Prefix.make ip ⟨31, by decide⟩ && !c.nonRouting &&
    !c.nonForwarding && Rib.mainPreference c == (0, 0)

/-- What the liveness needs of router `i`, by computation. -/
def liveCheck (i : Nat) (r : Router) : Bool := List.and [
  r.bgpLinks.all (fun l => l.sender != i && l.session.reverse.advertiseInactive &&
    connFor r l.session.remoteIp),
  (i != 108 || r.base.any (fun c => c.network == FatTree.dst && c.bgp.isNone && !c.generated &&
    c.protocol == .connected && !c.nonRouting && Rib.mainPreference c == (0, 0))),
  (i != 108 || ((configAt snapshot 108).routingPolicies.find? redistName).isSome)]

def liveChecks : Bool :=
  network.stepCheck && (List.finRange network.size).all fun i => liveCheck i network.routers[i]

theorem liveChecks_ok : liveChecks = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by
  have h := liveChecks_ok
  simp only [liveChecks, Bool.and_eq_true] at h
  exact h.1

theorem liveCheck_spec (i : Fin network.size) :
    (∀ l ∈ network.routers[i].bgpLinks, l.sender ≠ i.val ∧
      l.session.reverse.advertiseInactive = true ∧
      ∃ c ∈ network.routers[i].base, c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
        c.nonRouting = false ∧ c.nonForwarding = false ∧ Rib.mainPreference c = (0, 0)) ∧
    (i.val = 108 → ∃ c ∈ network.routers[i].base, c.network = FatTree.dst ∧ c.bgp = none ∧
      c.generated = false ∧ c.protocol = .connected ∧ c.nonRouting = false ∧
      Rib.mainPreference c = (0, 0)) ∧
    (i.val = 108 → ((configAt snapshot 108).routingPolicies.find? redistName).isSome = true) := by
  have h := liveChecks_ok
  simp only [liveChecks, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.2 i (List.mem_finRange i)
  simp only [liveCheck, connFor, List.and_cons, List.and_nil, Bool.and_true, Bool.and_eq_true,
    Array.all_eq_true', Array.any_eq_true', bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  obtain ⟨hl, h1, h2⟩ := h
  refine ⟨fun l hl' => ?_, fun he => ?_, fun he => ?_⟩
  · obtain ⟨⟨hne, hai⟩, c, hc, ⟨⟨⟨hn, hnr⟩, hnf⟩, hz⟩⟩ := hl l hl'
    exact ⟨hne, hai, c, hc, hn, hnr, hnf, hz⟩
  · rcases h1 with h1 | ⟨c, hc, ⟨⟨⟨⟨⟨hn, hb⟩, hg⟩, hp⟩, hnr⟩, hz⟩⟩
    · exact absurd he h1
    · exact ⟨c, hc, hn, hb, hg, hp, hnr, hz⟩
  · rcases h2 with h2 | h2
    · exact absurd he h2
    · exact h2

/-! ## The converged predicates -/

/-- The converged predicates of router `v`. -/
def Q (v : Fin network.size) : Pred → RouterState → Prop
  | .conn, s => (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true) ∧
      (v.val = 108 → ∃ y ∈ s.main, y.network = FatTree.dst ∧ y.bgp = none ∧
        y.generated = false ∧ y.protocol = .connected)
  | .sel, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ BIface (role v) r

/-! ## One update -/

theorem states_self (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [index_eq]
  unfold Network.states
  simp

theorem quiet_nh {v : Fin network.size} {x : Input} (hx : FatTree.Quiet network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  simp only [FatTree.Quiet] at hx
  subst hx
  simp at ha

/-- An update of router `v`: the result of its step. -/
theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (quiet_nh hx)

/-! ## Candidates are in the interface -/

theorem orig_fits (i : Fin network.size) :
    ∀ p, network.routers[i].bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination network.routers[i].config p →
      ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
      ∀ x, P i x → InBlock block x →
        FitsOptP block (BIface (role i)) (Bgp.redistribute network.routers[i].config p pol mech x) := by
  obtain ⟨hidx, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨p0, hp0, _, hred, hind⟩, hexp, _, _⟩ := routerCheck_spec (routerCheck_of i)
  have hcfg := config_eq i
  intro p hp name mech hm pol hpol x hx hin
  rw [hp0] at hp; cases hp
  rcases iface_cases hx with hx | ⟨he, hxb, hxg⟩
  · rw [redistribute_bgp (biface_isBgp hx)]
    intro y hy; cases hy
  · have h108 : i.val = 108 := role_e0.mp he
    simp only [bgpOrigination, hexp, ↓reduceIte, hred, hind, List.mem_cons, Prod.mk.injEq,
      List.mem_nil_iff, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some] at hpol
      have hpol' : pol = (((configAt snapshot 108).routingPolicies.find? redistName).get!) := by
        rw [← h108, ← hcfg, hpol]; rfl
      rw [hcfg, h108, hpol']
      refine fitsOptP_of_triple (triple_mono (orig_e0 p0 x hxb hxg (inBlock_dst hin)) ?_)
      intro o ho z hz
      have he' : role 108 = .e0 := h108 ▸ he
      rw [he']
      exact ho z hz
    · simp at hpol

theorem send_fits (i : Fin network.size) :
    ∀ l ∈ network.routers[i].bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
      SendFitsP block (BIface (role i)) k l.session.reverse network.routers[i].config l.session x := by
  obtain ⟨hidx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlinks, _⟩ :=
    routerCheck_spec (routerCheck_of i)
  have hcfg := config_eq i
  intro l hl k hk x hx hin
  have hlt := (hlinks l hl).1
  have hkk : k = network.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
  subst hkk
  have hcu := config_eq ⟨l.sender, hlt⟩
  rcases iface_cases hx with hx | ⟨he, hxb, hxg⟩
  · refine sendFitsP_of_bgp hcu (biface_isBgp hx) ?_
    rw [hcfg]
    exact keep_triple hl hx (inBlock_dst hin)
  · refine sendFitsP_of_main hcu (triple_bgp_none hxb) fun _ => ⟨hxg, ?_⟩
    rw [hcfg]
    exact main_triple hl he hxb hxg (inBlock_dst hin)

/-- **The candidates of a router are in its interface**, when the states it reads keep the
invariant. -/
theorem cands_fit (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w : Fin network.size, Inv w (Y w)) {p : BgpProcess}
    (hp : network.routers[v].bgp = some p) {old : RouterState} (hold : Inv v old) {oldMain : Rib}
    {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p (network.states Y) old oldMain #[] =
      .ok cands) :
    Every (FitsP block (BIface (role v))) cands := by
  obtain ⟨hidx, _, _, _, _, _, _, _, _, _, _, _, hann, hext,
    ⟨p0, hp0, hagg, _, _⟩, _, hlinks, _⟩ := routerCheck_spec (routerCheck_of v)
  have hpp := Option.some.inj (hp0.symm.trans hp)
  subst hpp
  refine bgpCandidates_fits (Pold := P v) (Pk := P) (M := M v) h hann hagg
    (orig_fits v p0 hp0) ?_ ?_ ?_ (send_fits v) (Every.ofKeepsP hold).1 (by simp)
    (fun l _ => (Every.ofKeepsP (inv_states Y hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (inv_states Y hY l.sender)).2.2.1)
  · intro ip s hs; rw [hext] at hs; simp at hs
  · intro l hl k _; exact (hlinks l hl).2.1
  · intro l hl k _; exact (hlinks l hl).2.2

/-- What a router selects for the destination after an update: candidates. -/
theorem selected_fits (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w : Fin network.size, Inv w (Y w)) (x : Input) (hx : FatTree.Quiet network v x)
    {st : RouterState} (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    {b : Route} (hb : b ∈ st.bgpBest) (hn : b.network = FatTree.dst) : BIface (role v) b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨p0, hp0, _⟩, _⟩ :=
    routerCheck_spec (routerCheck_of v)
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp0 hbgp
  simp only [FatTree.Quiet] at hx
  subst hx
  have hold : Inv v (network.states Y network.routers[v].index) := by
    rw [states_self]; exact hY v
  have := cands_fit v Y hY hp0 hold hc
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (by rw [← heq]; exact hb))
  exact this b hbc (by simp [InBlock, block, hn])

end FatTree.Irregular.K12.VF
