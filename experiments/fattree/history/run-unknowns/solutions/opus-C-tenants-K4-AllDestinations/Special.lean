import experiments.fattree.runs.trial.Cb

/-!
# The two special links and the origination, for any destination

The links core3 → aggr1_1 and aggr1_0 → core0 are left out of the table (`special`): their
import policies match a community list of two lines, which the staged resolver does not handle.
Their conditions are proved per destination by `route_vc` on the interpreter, for any session
with the values of the actual one (`Sess113`, `Sess28`, checked by computation: they mention no
route). This file turns those conditions, and the origination's, into the fields of `Facts`.
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- What the transfer over core3 → aggr1_1 reads of its session. -/
def Sess113 (s : Bgp.Session) : Prop :=
  PreInfo.of s.reverse = { isEbgp := true, mode := AllowRemoteAsOut.always, remoteAs := 4200001101, remoteIp := ⟨1681915919⟩, remoteRouterId := ⟨2886729737⟩, localRouterId := ⟨2886729731⟩, clientToClient := true, rrClient := false, receiverIds := #[2886729737, 2886729737, 2886729737, 2886729737], clusterId := some 2886729731, admin := 20 } ∧
  PostInfo.of s.reverse = { isEbgp := true, localAs := 4200100003, localIp := ⟨1681915918⟩, sendCommunity := true, sendExtendedCommunity := false } ∧
  ImportInfo.of s = { isEbgp := true, localAs := 4200001101, remoteIp := ⟨1681915918⟩, admin := 20, rrClient := false } ∧
  s.reverse.localEnd.af.exportPolicy = "~BGP_PEER_EXPORT_POLICY:default:100.64.0.15~" ∧
  s.localEnd.af.importPolicy = some "FROM-CORE3" ∧
  s.remoteAs = 4200100003 ∧ s.localIp = ⟨1681915919⟩

/-- What the transfer over aggr1_0 → core0 reads of its session. -/
def Sess28 (s : Bgp.Session) : Prop :=
  PreInfo.of s.reverse = { isEbgp := true, mode := AllowRemoteAsOut.always, remoteAs := 4200100000, remoteIp := ⟨1681915912⟩, remoteRouterId := ⟨2886729728⟩, localRouterId := ⟨2886729736⟩, clientToClient := true, rrClient := false, receiverIds := #[2886729728, 2886729728, 2886729728, 2886729728], clusterId := some 2886729736, admin := 20 } ∧
  PostInfo.of s.reverse = { isEbgp := true, localAs := 4200001100, localIp := ⟨1681915913⟩, sendCommunity := true, sendExtendedCommunity := false } ∧
  ImportInfo.of s = { isEbgp := true, localAs := 4200100000, remoteIp := ⟨1681915913⟩, admin := 20, rrClient := false } ∧
  s.reverse.localEnd.af.exportPolicy = "~BGP_PEER_EXPORT_POLICY:default:100.64.0.8~" ∧
  s.localEnd.af.importPolicy = some "FROM-AGGR1_0" ∧
  s.remoteAs = 4200001100 ∧ s.localIp = ⟨1681915912⟩

instance (s : Bgp.Session) : Decidable (Sess113 s) := by unfold Sess113; infer_instance
instance (s : Bgp.Session) : Decidable (Sess28 s) := by unfold Sess28; infer_instance

/-- The sessions of the two special links, by computation. -/
def sessCheck : Bool :=
  (network.routers[3]!).bgpLinks.all (fun l => l.sender != 11 || decide (Sess113 l.session)) &&
  (network.routers[8]!).bgpLinks.all (fun l => l.sender != 2 || decide (Sess28 l.session))

theorem spec_of {D : Dest} (hB : bridgeCheck = true) (hS : sessCheck = true)
    (h113 : ∀ s, Sess113 s → ∀ x, x.network = D.d → PB D (.core 1) x →
      Triple (transfer snapshot.configs[11]! snapshot.configs[3]! s x) True
        (fun o => ∀ z, o = some z → PR D (D.role 3) z) (fun _ => True))
    (h28 : ∀ s, Sess28 s → ∀ x, x.network = D.d → PB D (D.role 2) x →
      Triple (transfer snapshot.configs[2]! snapshot.configs[8]! s x) True
        (fun o => ∀ z, o = some z → PR D (.core 0) z) (fun _ => True)) :
    ∀ (v : Nat) (l : BgpLink), l ∈ (network.routers[v]!).bgpLinks →
      special.contains (l.sender, v) = true → ∀ x, x.network = D.d → PB D (D.role l.sender) x →
      Triple (transfer (network.routers[l.sender]!).config (network.routers[v]!).config
        l.session x) True (fun o => ∀ z, o = some z → PR D (D.role v) z) (fun _ => True) := by
  intro v l hl hsp x hx hpb
  simp only [sessCheck, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne,
    ne_eq, decide_eq_true_eq] at hS
  have hsz : network.routers.size = 20 := network_size
  have hsz' : network.size = 20 := network_size
  have hor : D.origin ≥ 12 := by unfold Dest.origin; omega
  simp [special] at hsp
  rcases hsp with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · have hs : Sess113 l.session := by
      rcases hS.1 l hl with h | h
      · exact absurd h1 h
      · exact h
    rw [h1] at hpb ⊢
    rw [getElem!_pos network.routers 11 (by omega), getElem!_pos network.routers 3 (by omega),
      show network.routers[11].config = snapshot.configs[11]! from cfg_eq hB ⟨11, by omega⟩,
      show network.routers[3].config = snapshot.configs[3]! from cfg_eq hB ⟨3, by omega⟩]
    have : D.role 11 = .core 1 := by simp [Dest.role]; omega
    rw [this] at hpb
    exact h113 _ hs x hx hpb
  · have hs : Sess28 l.session := by
      rcases hS.2 l hl with h | h
      · exact absurd h1 h
      · exact h
    rw [h1] at hpb ⊢
    rw [getElem!_pos network.routers 2 (by omega), getElem!_pos network.routers 8 (by omega),
      show network.routers[2].config = snapshot.configs[2]! from cfg_eq hB ⟨2, by omega⟩,
      show network.routers[8].config = snapshot.configs[8]! from cfg_eq hB ⟨8, by omega⟩]
    have : D.role 8 = .core 0 := by simp [Dest.role, Dest.origin]; omega
    rw [this]
    exact h28 _ hs x hx hpb

theorem orig_of {D : Dest} (hB : bridgeCheck = true) (ho : D.origin < network.size)
    (h : ∀ (p : BgpProcess) x, NonBgp x → x.network = D.d →
      Triple (Bgp.redistribute snapshot.configs[D.origin]! p
        (NameMap.find? snapshot.configs[D.origin]!.routingPolicies
          "~BGP_REDISTRIBUTION_POLICY:default~").get! .redistribute x) True
        (fun o => ∃ z, o = some z ∧ PB D .origin z) (fun _ => False)) :
    ∀ (p : BgpProcess) (pol : RoutingPolicy),
      (network.routers[D.origin]!).config.routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~" = some pol →
      ∀ x, NonBgp x → x.network = D.d →
      Triple (Bgp.redistribute (network.routers[D.origin]!).config p pol .redistribute x) True
        (fun o => ∃ z, o = some z ∧ PB D .origin z) (fun _ => False) := by
  intro p pol hpol x hx hn
  rw [getElem!_pos network.routers D.origin ho,
    show network.routers[D.origin].config = snapshot.configs[D.origin]! from
      cfg_eq hB ⟨D.origin, ho⟩] at hpol ⊢
  have : pol = (NameMap.find? snapshot.configs[D.origin]!.routingPolicies
      "~BGP_REDISTRIBUTION_POLICY:default~").get! := by rw [hpol]; rfl
  rw [this]
  exact h p x hx hn

end FatTree.Tenants.K4.Sol
