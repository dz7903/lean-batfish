import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Generic

/-!
# Facts about the configurations, checked by computation

Each fact is about the topology or the configurations of the routers (literals of the snapshot),
and mentions no route the routers exchange: what the routers run, their links, which of their
configured routes are for the destination, the residual program of `edge0_0`'s origination
policy. Each is a Boolean check over all routers, decided by `native_decide`.

The facts are stated for a network `M` equal to the fat tree `N`, so that terms that index its
routers are elaborated without unfolding the snapshot.
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree

/-- The block of routes the invariant is about: those for the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

/-- `edge0_0`. -/
def e00 : Nat := 1200

/-- The tier of each role. -/
def tierOfRole : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | _ => 0

section
variable (M : Network)

/-! ## The routers -/

def idxB (i : Fin M.size) : Bool := M.routers[i].index == i.val &&
  uniqueHost FatTree.Guarded.K40.snapshot (configAt FatTree.Guarded.K40.snapshot i.val).hostname &&
  decide (i.val < FatTree.Guarded.K40.snapshot.configs.size) &&
  M.routers[i].config.hostname == (configAt FatTree.Guarded.K40.snapshot i.val).hostname

/-- What every router runs: BGP without multipath and aggregates for the destination, and
nothing else that could produce a route for the destination. -/
def runsB (r : Router) : Bool :=
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.all (outsideB blk ·.network)
    | none => false) &&
  r.ospf.isNone && r.isis.isNone && r.config.exportBgpFromBgpRib &&
  r.announcements.all (outsideB blk ·.network) && r.externalPeers.isEmpty &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) && r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) && fwdRouterB r

def linkB (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < M.size) && l.sender != r.index &&
  !l.session.reverse.additionalPaths &&
  l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
  r.base.any (fun y => !y.nonRouting && y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)

def roleB (i : Fin M.size) : Bool :=
  tier (hostOf M i) == some (tierOfRole (role i.val)) && (role i.val == 0) == (i.val == e00) &&
  decide (role i.val ≤ 5) &&
  (if role i.val == 0 then
    M.routers[i].base.all (fun y => outsideB blk y.network ||
      (y.protocol == .connected && y.bgp.isNone && !y.generated && !y.nonRouting)) &&
    M.routers[i].base.any (fun y => y.network == FatTree.dst)
  else M.routers[i].base.all (outsideB blk ·.network))

def origB : Bool :=
  match M.routers[e00]!.bgp with
  | some p => p.routerId == ⟨2886730148⟩ && p.ebgpAdminCost == 20 &&
    (p.redistributionPolicy.bind M.routers[e00]!.config.routingPolicies.find?).isSome &&
    (bgpOrigination M.routers[e00]!.config p).all fun (name, _) =>
      match name.bind M.routers[e00]!.config.routingPolicies.find? with
      | none => true
      | some pol => resolvePolicy (ciOrig M.routers[e00]!.config) pol == Torig
  | none => false

/-- All the checks. -/
def allB : Bool :=
  (List.finRange M.size).all (fun i => idxB M i && runsB M.routers[i] &&
    M.routers[i].bgpLinks.all (linkB M M.routers[i]) && roleB M i) &&
  M.stepCheck && origB M && decide (e00 < M.size)

end

theorem config_mem_of_eq (s : Snapshot) (M' : Network) (h : M' = Network.ofSnapshot s)
    (i : Fin M'.size) : M'.routers[i].config ∈ s.configs := by
  subst h; exact config_mem_of_ofSnapshot s i

theorem fin_all {M : Network} {p : Fin M.size → Bool} (i : Fin M.size)
    (h : (List.finRange M.size).all p = true) : p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem allB_ok : allB N = true := by native_decide

section
variable {M : Network} (hM : M = N)
include hM

theorem allB_M : allB M = true := hM ▸ allB_ok

theorem router_checks (i : Fin M.size) : idxB M i = true ∧ runsB M.routers[i] = true ∧
    M.routers[i].bgpLinks.all (linkB M M.routers[i]) = true ∧ roleB M i = true := by
  have h := allB_M hM
  simp only [allB, Bool.and_eq_true] at h
  have := fin_all i h.1.1.1
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem stepCheck_ok : M.stepCheck = true := by
  have h := allB_M hM
  simp only [allB, Bool.and_eq_true] at h
  exact h.1.1.2

theorem e00_lt : e00 < M.size := by
  have h := allB_M hM
  simp only [allB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem index_eq (i : Fin M.size) : M.routers[i].index = i.val := by
  have := (router_checks hM i).1
  simp only [idxB, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1

theorem config_eq (i : Fin M.size) :
    M.routers[i].config = configAt FatTree.Guarded.K40.snapshot i.val := by
  have := (router_checks hM i).1
  simp only [idxB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨_, hu⟩, hlt⟩, hh⟩ := this
  rw [configAt_eq] at hu hh ⊢
  rw [getElem!_pos FatTree.Guarded.K40.snapshot.configs i.val hlt] at hu hh ⊢
  exact config_eq_of_hostname _ (config_mem_of_eq _ M hM i) hlt hu hh

structure Runs (r : Router) : Prop where
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates.all (outsideB blk ·.network) = true
  ospf : r.ospf = none
  isis : r.isis = none
  fromRib : r.config.exportBgpFromBgpRib = true
  announcements : r.announcements.all (outsideB blk ·.network) = true
  external : r.externalPeers = #[]
  statics : r.conditionalStatics.all (outsideB blk ·.network) = true
  generated : r.vrf.generatedRoutes.all (outsideB blk ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB blk ·.network) = true
  isisLocal1 : r.isisLocal1.all (outsideB blk ·.network) = true
  isisLocal2 : r.isisLocal2.all (outsideB blk ·.network) = true
  fwd : fwdRouterB r = true

theorem runs (i : Fin M.size) : Runs M.routers[i] := by
  have h := (router_checks hM i).2.1
  simp only [runsB, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, ho⟩, hi⟩, he⟩, ha⟩, hx⟩, hs⟩, hg⟩, hol⟩, hi1⟩, hi2⟩, hf⟩ := h
  refine ⟨?_, ho, hi, he, ha, hx, hs, hg, hol, hi1, hi2, hf⟩
  split at hb
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact ⟨p, hp, hb.1, hb.2⟩
  · cases hb

theorem link_facts {i : Fin M.size} {l : BgpLink} (hl : l ∈ M.routers[i].bgpLinks) :
    l.sender < M.size ∧ l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true ∧
      ∃ y ∈ M.routers[i].base, y.nonRouting = false ∧
        y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ := by
  have h := Array.all_eq_true'.mp (router_checks hM i).2.2.1 l hl
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.any_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hlt, hne⟩, hap⟩, hg⟩, y, hy, hnr, hn⟩ := h
  rw [index_eq hM] at hne
  exact ⟨hlt, hne, hap, hg, y, hy, hnr, hn⟩

theorem tier_role (i : Fin M.size) : tier (hostOf M i) = some (tierOfRole (role i.val)) := by
  have h := (router_checks hM i).2.2.2
  simp only [roleB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem role_zero_iff (i : Fin M.size) : role i.val = 0 ↔ i.val = e00 := by
  have h := (router_checks hM i).2.2.2
  simp only [roleB, Bool.and_eq_true, beq_iff_eq] at h
  have := h.1.1.2
  simp only [Bool.beq_eq_decide_eq, decide_eq_decide] at this
  exact this

theorem role_le (i : Fin M.size) : role i.val ≤ 5 := by
  have h := (router_checks hM i).2.2.2
  simp only [roleB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem base_outside {i : Fin M.size} (h : role i.val ≠ 0) :
    ∀ y ∈ M.routers[i].base, y.network ≠ FatTree.dst := by
  have h' := (router_checks hM i).2.2.2
  simp only [roleB, Bool.and_eq_true] at h'
  have h2 := h'.2
  rw [if_neg (by simpa using h)] at h2
  intro y hy hn
  have := Array.all_eq_true'.mp h2 y hy
  simp [outsideB, blk, hn] at this

theorem base_e00 {i : Fin M.size} (h : role i.val = 0) :
    (∀ y ∈ M.routers[i].base, y.network = FatTree.dst →
      y.protocol = .connected ∧ y.bgp = none ∧ y.generated = false ∧ y.nonRouting = false) ∧
    ∃ y ∈ M.routers[i].base, y.network = FatTree.dst := by
  have h' := (router_checks hM i).2.2.2
  simp only [roleB, Bool.and_eq_true] at h'
  have h2 := h'.2
  rw [if_pos (by simpa using h)] at h2
  simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', beq_iff_eq] at h2
  refine ⟨fun y hy hn => ?_, h2.2⟩
  have := h2.1 y hy
  simp [outsideB, blk, hn] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem orig_facts {i : Fin M.size} (h : i.val = e00) {p : BgpProcess}
    (hp : M.routers[i].bgp = some p) :
    p.routerId = ⟨2886730148⟩ ∧ p.ebgpAdminCost = 20 ∧
      (∀ name mech, (name, mech) ∈ bgpOrigination M.routers[i].config p → ∀ pol,
        name.bind M.routers[i].config.routingPolicies.find? = some pol →
        resolvePolicy (ciOrig M.routers[i].config) pol = Torig) ∧
      ∃ pol, p.redistributionPolicy.bind M.routers[i].config.routingPolicies.find? = some pol := by
  have hr : M.routers[e00]! = M.routers[i] := by
    rw [← h]; exact getElem!_pos M.routers i.val i.isLt
  have h0 := allB_M hM
  simp only [allB, Bool.and_eq_true] at h0
  have := h0.1.2
  unfold origB at this
  rw [hr, hp] at this
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := this
  refine ⟨h1, h2, fun name mech hm pol hpol => ?_, Option.isSome_iff_exists.mp h4⟩
  have := h3 (name, mech) hm
  simp only [hpol, beq_iff_eq] at this
  exact this

end

end VF40
