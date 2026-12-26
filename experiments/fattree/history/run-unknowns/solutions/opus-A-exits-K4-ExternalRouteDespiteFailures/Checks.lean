import experiments.fattree.runs.trial.Session
import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External

/-!
# Facts about the 4-pod fat tree, checked by evaluation
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The tenant sets: one or two of the 8 tenants. -/
def allS : List (List Nat) :=
  ((List.range 8).map fun t => [t + 1]) ++
  ((List.range 8).flatMap fun a => (List.range 8).filterMap fun b =>
    if a < b then some [a + 1, b + 1] else none)

theorem allS_single_b : (List.range 9).all (fun a => !(decide (1 ≤ a)) || allS.contains [a]) = true := by
  native_decide

theorem allS_pair_b : (List.range 9).all (fun a => (List.range 9).all fun b =>
    !(decide (1 ≤ a ∧ a < b)) || allS.contains [a, b]) = true := by native_decide

theorem allS_single (a : Nat) (h9 : a < 9) (h1 : 1 ≤ a) : [a] ∈ allS := by
  have := allS_single_b
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.contains_iff_mem] at this
  rcases this a h9 with h | h
  · omega
  · exact h

theorem allS_pair (a : Nat) (ha : a < 9) (b : Nat) (hb : b < 9) (h : 1 ≤ a ∧ a < b) :
    [a, b] ∈ allS := by
  have := allS_pair_b
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.contains_iff_mem] at this
  rcases this a ha b hb with h' | h'
  · exact absurd h h'
  · exact h'

theorem mem_allS {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    ∃ S' ∈ allS, ∀ t, t ∈ S ↔ t ∈ S' := by
  match S, hne, h2 with
  | [a], _, _ =>
    have ha := hS a (by simp)
    exact ⟨[a], allS_single a (by omega) ha.1, fun t => Iff.rfl⟩
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact ⟨[a, b], allS_pair a (by omega) b (by omega) ⟨ha.1, h⟩, fun t => Iff.rfl⟩
    · exact ⟨[a], allS_single a (by omega) ha.1, fun t => by simp⟩
    · exact ⟨[b, a], allS_pair b (by omega) a (by omega) ⟨hb.1, h⟩, fun t => by simp; omega⟩
  | _ :: _ :: _ :: _, _, h => exfalso; simp only [List.length_cons] at h; omega

/-- The tracked communities of a route for the tenants `S`, below the cores (`down`), learned
from the WAN (`ext`). -/
def KS (S : List Nat) (down ext : Bool) : Bits := fun c =>
  S.any (fun t => c == tenantTag t) || (down && c == downTag) || (ext && c == externalTag)

/-- Tiers: 0 edge, 1 aggregation, 2 core. -/
def tierOf (i : Fin network.size) : Nat := (FatTree.tier (hostOf network i)).getD 0

/-- Routes below the cores carry `downTag`. -/
def downAt (i : Fin network.size) : Bool := tierOf i < 2

/-- The tracked communities of a route for `S` at router `i`. -/
def KAt (S : List Nat) (i : Fin network.size) : Bits := KS S (downAt i) true

/-- The AS of router `i`, as its sessions see it. -/
def asOf (i : Fin network.size) : Nat :=
  (network.routers[i].bgpLinks[0]?.map (·.session.localAs)).getD 0

/-- The ASes of the routers above router `i`. -/
def above (i : Fin network.size) : List Nat :=
  (List.finRange network.size).filterMap fun j =>
    if tierOf i < tierOf j then some (asOf j) else none

end FatTree.Exits.K4.Trial
namespace FatTree.Exits.K4.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- Bits agree on the tracked communities. -/
def bitsEq (a b : Bits) : Bool := tracked.all fun c => a c == b c

/-- What a route for `S` at sender `k` becomes at router `i` over link `l`: `none` if the
abstraction fails, `some none` if it is refused, `some (some a)` if it arrives with bits `a`. -/
def crossing (S : List Nat) (i k : Fin network.size) (l : BgpLink) : Option (Option Bits) :=
  let kc := network.routers[k].config
  let ic := network.routers[i].config
  let s := l.session.reverse
  match kc.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => none
  | some P =>
    match aProcess ⟨kc, KAt S k⟩ P with
    | none => none
    | some (false, _) => some none
    | some (true, a) =>
      match l.session.localEnd.af.importPolicy.bind ic.routingPolicies.find? with
      | none => none
      | some P' =>
        match aProcess ⟨ic, a⟩ P' with
        | none => none
        | some (false, _) => some none
        | some (true, a') => some (some a')

/-- The checks on one link `l` of router `i`. -/
def linkCheck (i : Fin network.size) (l : BgpLink) : Bool :=
  if hk : l.sender < network.size then
    let k : Fin network.size := ⟨l.sender, hk⟩
    let kr := network.routers[k]
    let ir := network.routers[i]
    let s := l.session.reverse
    !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty && s.isEbgp &&
    s.localEnd.af.capabilities.sendCommunity &&
    s.localEnd.af.capabilities.allowRemoteAsOut != .exceptReceivedFrom &&
    l.session.isEbgp && l.session.localAs == asOf i && l.session.remoteAs == asOf k &&
    l.sender != i.val &&
    (match kr.config.routingPolicies.find? s.localEnd.af.exportPolicy with
      | some P => callOk kr.config (defaultNames kr.config) policyFuel false P
      | none => false) &&
    (match l.session.localEnd.af.importPolicy.bind ir.config.routingPolicies.find? with
      | some P => callOk ir.config (defaultNames ir.config) policyFuel false P
      | none => false) &&
    -- the link's subnet is connected at `i`
    ir.base.any (fun b => b.nonRouting == false && b.nonForwarding == false &&
      b.network.containsIp l.session.remoteIp) &&
    allS.all fun S =>
      match crossing S i k l with
      | none => false
      | some none => true
      | some (some a) =>
        bitsEq a (KAt S i) && decide (4200000000 ≤ asOf i) && !(above k).contains (asOf i) &&
        asOf i != asOf k && (above i).contains (asOf k) && (above k).all (above i).contains
  else false

end FatTree.Exits.K4.Trial
namespace FatTree.Exits.K4.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The checks on router `i`. -/
def routerCheck (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.index == i.val && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.addPathSessions.isEmpty &&
  useOutputAttributesFor r.config == false && r.config.exportBgpFromBgpRib &&
  fwdRouterB r &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (fun b => fabricBlocks.any fun q => q.containsPrefix b.network) &&
  r.bgpLinks.all (linkCheck i) &&
  (if tierOf i == 2 then
    !r.externalPeers.isEmpty &&
    r.externalPeers.all fun (ip, s) =>
      s.isEbgp && decide (4200000000 ≤ s.localAs) &&
      ir_base_conn r ip &&
      match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
      | some P =>
        allS.all fun S => match aProcess ⟨r.config, KS S false false⟩ P with
          | some (true, a) => bitsEq a (KAt S i)
          | _ => false
      | none => false
  else r.externalPeers.isEmpty)
where
  ir_base_conn (r : Router) (ip : Ip) : Bool :=
    r.base.any (fun b => b.nonRouting == false && b.nonForwarding == false && b.network.containsIp ip)

end FatTree.Exits.K4.Trial
namespace FatTree.Exits.K4.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem routerCheck_all : ∀ i : Fin network.size, routerCheck i = true := by native_decide

theorem allS_ok : ∀ S ∈ allS, ∀ d e : Bool, KS S d e Bgp.noAdvertise = false ∧
    KS S d e Bgp.noExport = false := by native_decide

end FatTree.Exits.K4.Trial
namespace FatTree.Exits.K4.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem ks_tracked : ∀ S ∈ allS, ∀ d e : Bool,
    (∀ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], KS S d e (tenantTag t) = decide (t ∈ S)) ∧
    KS S d e downTag = d ∧ KS S d e externalTag = e ∧ KS S d e Bgp.noExport = false ∧
    KS S d e Bgp.noAdvertise = false := by native_decide

theorem mem_tracked {c : Community} (h : c ∈ tracked) :
    (∃ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], c = tenantTag t) ∨ c = downTag ∨ c = externalTag ∨
      c = Bgp.noExport ∨ c = Bgp.noAdvertise := by
  simp only [tracked, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

end FatTree.Exits.K4.Trial
