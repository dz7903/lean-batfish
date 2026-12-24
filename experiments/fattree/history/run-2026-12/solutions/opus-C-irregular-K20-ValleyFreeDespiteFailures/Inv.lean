import experiments.fattree.runs.trial.Keep
import experiments.fattree.runs.trial.Orig
import experiments.fattree.runs.trial.Glue

/-!
# The invariant

Every router keeps the block of the destination in the interface of its role
(`KeepsBlockP`), and every route it holds is usable for forwarding (`AllFwd`). An update keeps
both: the conditions on the routes the BGP links carry are `keep_vc` (by the solver), what
`edge0_0` originates is `orig_keep` (by the solver), and the rest are checks on the
configurations (`routerChecks`, by computation).
-/

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory Std.WP

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == dst

/-- The interface of router `i`. -/
def P (i : Nat) (r : Route) : Prop := Iface (role i) r

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (s : RouterState) : Prop :=
  KeepsBlockP block (P v) s ∧ AllFwd s

/-! ## Checks on the configurations -/

/-- What a BGP link of router `i` must satisfy. -/
def linkCheck (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && l.sender != i &&
  (network.routers[l.sender]?).any (fun _ => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)) &&
  r.base.any (fun c => !c.nonRouting && c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)

/-- What router `i` must satisfy, checked by computation: nothing it is configured with is in
the block (but `edge0_0`'s connected route), no OSPF, IS-IS, aggregates or peers outside the
network, BGP without multipath, sessions without add-path, the address of each neighbor on a
connected subnet, and `edge0_0`'s origination policy. -/
def routerChecks (i : Nat) (r : Router) : Bool :=
  r.index == i && fwdRouterB r && r.config.exportBgpFromBgpRib &&
  r.bgp.any (fun p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty &&
    (role i != 0 || (p.redistributionPolicy == some origPolicyName &&
      p.independentNetworkPolicy == none))) &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (role i != 0 ||
    (r.base.all (fun y => y.network != dst ||
      (!y.generated && y.bgp.isNone && y.protocol == .connected && !y.nonRouting)) &&
    r.base.any (fun y => y.network == dst && !y.nonRouting))) &&
  (role i == 0 || r.base.all (outsideB block ·.network)) &&
  r.bgpLinks.all (linkCheck i r)

/-- All the checks, with the network's own (`stepCheck`), and `edge0_0`'s place. -/
def allChecks : Bool :=
  network.stepCheck &&
  (List.range network.size).all (fun i => routerChecks i network.routers[i]!) &&
  decide (300 < network.size) && role 300 == 0 &&
  network.routers[300]!.config.hostname == snapshot.configs[300]!.hostname &&
  uniqueHost snapshot snapshot.configs[300]!.hostname && decide (300 < snapshot.configs.size) &&
  (List.range network.size).all (fun i => (role i != 0 || i == 300) && roles.contains (role i))

theorem allChecks_ok : allChecks = true := by native_decide

theorem allChecks_spec : network.stepCheck = true ∧
    (∀ i < network.size, routerChecks i network.routers[i]! = true) ∧
    300 < network.size ∧ role 300 = 0 ∧
    network.routers[300]!.config.hostname = snapshot.configs[300]!.hostname ∧
    uniqueHost snapshot snapshot.configs[300]!.hostname = true ∧ 300 < snapshot.configs.size ∧
    ∀ i < network.size, (role i = 0 → i = 300) ∧ role i ∈ roles := by
  have := allChecks_ok
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := this
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun i hi => ?_⟩
  have := h8 i hi
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem] at this
  exact ⟨fun h0 => this.1.resolve_left (fun h => h h0), by simpa using this.2⟩

theorem only_e00 (v : Fin network.size) (h : role v = 0) : v.val = 300 :=
  (allChecks_spec.2.2.2.2.2.2.2 v v.isLt).1 h

theorem e00_lt : 300 < network.size := allChecks_spec.2.2.1

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨300, e00_lt⟩

theorem role_e00 : role 300 = 0 := allChecks_spec.2.2.2.1

/-- `edge0_0`'s configuration is the snapshot's. -/
theorem config_e00 : (network.routers[300]'e00_lt).config = snapshot.configs[300]! := by
  obtain ⟨_, _, _, _, hname, huniq, hlt, _⟩ := allChecks_spec
  have hmem : (network.routers[300]'e00_lt).config ∈ snapshot.configs := by
    have := config_mem_of_ofSnapshot snapshot (m := fun _ => true)
    with_unfolding_all exact this ⟨300, e00_lt⟩
  rw [getElem!_pos snapshot.configs 300 hlt] at hname huniq ⊢
  rw [getElem!_pos network.routers 300 e00_lt] at hname
  exact config_eq_of_hostname snapshot hmem hlt huniq hname

/-- What the checks say of a router. -/
structure RSpec (v : Nat) (r : Router) : Prop where
  index : r.index = v
  fwd : fwdRouterB r = true
  exp : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[] ∧
    (role v = 0 → p.redistributionPolicy = some origPolicyName ∧ p.independentNetworkPolicy = none)
  cstat : r.conditionalStatics.all (outsideB block ·.network) = true
  gen : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  isis1 : r.isisLocal1.all (outsideB block ·.network) = true
  isis2 : r.isisLocal2.all (outsideB block ·.network) = true
  ospf : r.ospf = none
  isis : r.isis = none
  ann : r.announcements = #[]
  ext : r.externalPeers = #[]
  base0 : role v = 0 → ∀ y ∈ r.base, y.network = dst →
    y.generated = false ∧ y.bgp = none ∧ y.protocol = .connected ∧ y.nonRouting = false
  base0' : role v = 0 → ∃ y ∈ r.base, y.network = dst ∧ y.nonRouting = false
  base : role v ≠ 0 → r.base.all (outsideB block ·.network) = true
  links : ∀ l ∈ r.bgpLinks, linkCheck v r l = true

theorem rspec (v : Fin network.size) : RSpec v network.routers[v] := by
  have h := allChecks_spec.2.1 v v.isLt
  rw [getElem!_pos network.routers v.val v.isLt] at h
  simp only [routerChecks, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Bool.or_eq_true, bne_iff_ne, ne_eq, Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hfwd⟩, hexp⟩, hbgp⟩, hcs⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩,
    hisis⟩, hann⟩, hext⟩, hb0⟩, hb⟩, hl⟩ := h
  refine ⟨hidx, hfwd, hexp, ?_, Array.all_eq_true'.mpr hcs, Array.all_eq_true'.mpr hgen,
    Array.all_eq_true'.mpr hol, Array.all_eq_true'.mpr hi1, Array.all_eq_true'.mpr hi2,
    hospf, hisis, hann, hext, ?_, ?_, ?_, hl⟩
  · obtain ⟨p, hp, hc⟩ := (Option.any_eq_true _ _).mp hbgp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨⟨hm, ha⟩, hr⟩ := hc
    refine ⟨p, hp, hm, ha, fun h0 => ?_⟩
    rcases hr with hr | hr
    · exact absurd h0 hr
    · exact hr
  · intro h0 y hy hyn
    rcases hb0 with hb0 | ⟨hall, _⟩
    · exact absurd h0 hb0
    · have := hall y hy
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none, beq_iff_eq] at this
      rcases this with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact absurd hyn h
      · exact ⟨h1, h2, h3, h4⟩
  · intro h0
    rcases hb0 with hb0 | ⟨_, hany⟩
    · exact absurd h0 hb0
    · obtain ⟨y, hy, hc⟩ := Array.any_eq_true'.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      exact ⟨y, hy, hc⟩
  · intro h0
    rcases hb with hb | hb
    · exact absurd hb h0
    · exact Array.all_eq_true'.mpr hb

theorem link_spec {v : Nat} {r : Router} {l : BgpLink} (h : linkCheck v r l = true) :
    l.sender < network.size ∧ l.sender ≠ v ∧
    (∃ k, network.routers[l.sender]? = some k ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true) ∧
    ∃ c ∈ r.base, c.nonRouting = false ∧
      c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ := by
  simp only [linkCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hlt, hne⟩, hk⟩, hc⟩ := h
  obtain ⟨k, hk, hk'⟩ := (Option.any_eq_true _ _).mp hk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk'
  obtain ⟨c, hc, hc'⟩ := Array.any_eq_true'.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc'
  exact ⟨hlt, hne, ⟨k, hk, hk'⟩, c, hc, hc'⟩

theorem index_eq (v : Fin network.size) : (network.routers[v]).index = v := (rspec v).index

/-! ## Interfaces -/

theorem iface_bgp {k : Nat} (hk : k ≠ 0) {x : Route} (h : Iface k x) : x.isBgpRoute = true := by
  rcases k with _ | _ | _ | _ | _ | k
  · contradiction
  all_goals
    simp only [Iface] at h
    obtain ⟨hg, _, a, ha, _⟩ := h
    exact isBgp_of (Q := fun _ => True) hg ⟨a, ha, trivial⟩

theorem src_of_iface {k : Nat} (hk : k ≠ 0) (hk6 : k ≠ 6) {x : Route} (h : Iface k x) : Src k x := by
  unfold Src
  split
  · contradiction
  · contradiction
  · exact h

theorem orig_iface {x : Route} (h : Orig x) : Iface 0 x := Or.inr h

theorem orig_bgp {x : Route} (h : Orig x) : x.isBgpRoute = true :=
  isBgp_of h.1 (by obtain ⟨a, ha, h⟩ := h.2.2; exact ⟨a, ha, h⟩)

/-! ## The routers' states as an update reads them -/

theorem states_inv {Y : network.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · simp only [h, ↓reduceDIte]; exact hY ⟨k, h⟩
  · simp only [h, ↓reduceDIte]; exact ⟨keepsBlockP_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem inv_empty (v : Fin network.size) : Inv v {} :=
  ⟨keepsBlockP_empty, by simp [AllFwd, RouterState.routes, Every]⟩

/-! ## The conditions of `step_blockP` -/

theorem mem_linkSpecs {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    (⟨l.sender, v, l.session, false, (role l.sender, role v)⟩ : LinkSpec (Nat × Nat)) ∈ linkSpecs ∧
    (role l.sender = 0 →
      (⟨l.sender, v, l.session, true, (6, role v)⟩ : LinkSpec (Nat × Nat)) ∈ linkSpecs) := by
  have hv : v.val ∈ List.range network.size := List.mem_range.mpr v.isLt
  have hl' : l ∈ network.routers[v.val]!.bgpLinks.toList := by
    rw [getElem!_pos network.routers v.val v.isLt]; exact Array.mem_toList_iff.mpr hl
  constructor
  · refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    split <;> simp
  · intro h0
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    simp [h0]

theorem cfgOf_eq {u : Nat} {k : Router} (hk : network.routers[u]? = some k) : cfgOf u = k.config := by
  simp [cfgOf, hk]

theorem keep_triple {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {x : Route} (hx : x.network = dst) (hsrc : Src (role l.sender) x) :
    Triple (transfer (cfgOf l.sender) (cfgOf v) l.session x) True
      (fun o => ∀ z, o = some z → Src (role v) z) (fun _ => True) :=
  keep_vc ⟨l.sender, v, l.session, false, (role l.sender, role v)⟩ (mem_linkSpecs hl).1 x
    (fun p hp => by cases hp; exact hx) hsrc

theorem keep_triple_main {v : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (h0 : role l.sender = 0)
    {x : Route} (hx : x.network = dst) (hsrc : Src 6 x) :
    Triple (transferMain (cfgOf l.sender) (cfgOf v) l.session x) True
      (fun o => ∀ z, o = some z → Src (role v) z) (fun _ => True) :=
  keep_vc ⟨l.sender, v, l.session, true, (6, role v)⟩ ((mem_linkSpecs hl).2 h0) x
    (fun p hp => by cases hp; exact hx) hsrc

theorem role_ne6 (i : Nat) : role i ≠ 6 := by
  by_cases hi : i < network.size
  · have := (allChecks_spec.2.2.2.2.2.2.2 i hi).2
    intro h; rw [h] at this; revert this; decide
  · unfold role
    rw [show network.routers[i]? = none from Array.getElem?_eq_none (by simpa using hi)]
    decide

theorem iface_of_src {k : Nat} (hk : k ≠ 6) {z : Route} (h : Src k z) : Iface k z := by
  unfold Src at h
  split at h
  · exact Or.inr h
  · contradiction
  · exact h

theorem send_fits_src (v : Fin network.size) :
    ∀ l ∈ network.routers[v].bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
      SendFitsP block (Src (role v)) k l.session.reverse (network.routers[v]).config l.session x := by
  intro l hl k hk x hx hin
  have hxn : x.network = dst := by simpa [InBlock, block] using hin
  have hcv : cfgOf v = (network.routers[v]).config := cfgOf_eq (by simp)
  apply sendFitsP_of_main (cv := (network.routers[v]).config) (cfgOf_eq hk).symm
  · -- What it sends from its BGP RIB.
    by_cases h0 : role l.sender = 0
    · unfold P at hx
      rw [h0] at hx
      rcases hx with ⟨_, hn, _⟩ | ho
      · exact triple_bgp_none hn
      · have := keep_triple hl hxn (by unfold Src; rw [h0]; exact ho)
        rwa [hcv] at this
    · have := keep_triple hl hxn (src_of_iface h0 (role_ne6 l.sender) hx)
      rwa [hcv] at this
  · -- What it sends from its main RIB.
    intro hnb
    by_cases h0 : role l.sender = 0
    · unfold P at hx
      rw [h0] at hx
      rcases hx with hc | ho
      · refine ⟨hc.1, ?_⟩
        have := keep_triple_main hl h0 hxn hc
        rwa [hcv] at this
      · rw [orig_bgp ho] at hnb; cases hnb
    · rw [iface_bgp h0 hx] at hnb; cases hnb

theorem send_fits (v : Fin network.size) :
    ∀ l ∈ network.routers[v].bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
      SendFitsP block (P (network.routers[v]).index) k l.session.reverse
        (network.routers[v]).config l.session x := by
  intro l hl k hk x hx hin
  rw [index_eq v]
  exact (send_fits_src v l hl k hk x hx hin).mono fun z h => iface_of_src (role_ne6 v) h

/-- What `edge0_0` originates is its own route. -/
theorem origination_e00 :
    ∀ p, (network.routers[e00]).bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination (network.routers[e00]).config p →
      ∀ pol, name.bind (network.routers[e00]).config.routingPolicies.find? = some pol →
      ∀ x, Iface 0 x → InBlock block x →
      FitsOptP block Orig (Bgp.redistribute (network.routers[e00]).config p pol mech x) := by
  intro p hp name mech hmem pol hpol x hx hin
  have hxn : x.network = dst := by simpa [InBlock, block] using hin
  rcases hx with hc | ho
  · obtain ⟨p', hp', _, _, hpols⟩ := (rspec e00).bgp
    rw [hp] at hp'; cases hp'
    obtain ⟨hred, hind⟩ := hpols role_e00
    have hcfg : (network.routers[e00]).config = snapshot.configs[300]! := config_e00
    have hexp := (rspec e00).exp
    simp only [bgpOrigination, hexp, ↓reduceIte, hred, hind, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcfg] at hpol ⊢
      simp only [Option.bind_some] at hpol
      have hpol' : pol = (snapshot.configs[300]!.routingPolicies.find? origPolicyName).get! := by
        rw [hpol]; rfl
      rw [hpol']
      exact fitsOptP_of_triple (triple_mono (orig_keep p x (Or.inl hc) hxn) fun o h z hz => h z hz)
    · simp at hpol
  · intro y hy
    rw [redistribute_bgpRoute (orig_bgp ho)] at hy
    cases hy

theorem origination (v : Fin network.size) :
    ∀ p, (network.routers[v]).bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination (network.routers[v]).config p →
      ∀ pol, name.bind (network.routers[v]).config.routingPolicies.find? = some pol →
      ∀ x, P (network.routers[v]).index x → InBlock block x →
      FitsOptP block (P (network.routers[v]).index) (Bgp.redistribute (network.routers[v]).config p pol mech x) := by
  intro p hp name mech hmem pol hpol x hx hin
  rw [index_eq v] at hx ⊢
  by_cases h0 : role v = 0
  · have hv : v = e00 := Fin.ext (only_e00 v h0)
    subst hv
    unfold P at hx ⊢
    rw [h0] at hx ⊢
    intro y hy hyin
    exact Or.inr (origination_e00 p hp name mech hmem pol hpol x hx hin y hy hyin)
  · intro y hy
    rw [redistribute_bgpRoute (iface_bgp h0 hx)] at hy
    cases hy

end FatTree.Irregular.K20.Trial
