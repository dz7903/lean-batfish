import solution.Topo

namespace Company

open LeanBatfish LeanBatfish.Ipsec

namespace Sol

/-- The site whose inner gateway of the same level we pair site `s`'s with. -/
def partner (s : Nat) : Nat := if s = 1 then 2 else 1

/-- What the inner gateway of level `l` at site `s` knows of site `t`'s. -/
def innerPeer (s t l : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

/-- The peer configuration of the inner gateway of level `l` at site `s` toward site `t`. -/
def innerTunnel (s t l : Nat) : IpsecPeerConfig :=
  tunnel innerProfile (innerAddress s l) t (innerPeer s t l)

def Good (s l : Nat) : Prop :=
  partner s ∈ otherSites 100 s ∧ s ∈ otherSites 100 (partner s) ∧
  innerName s l ≠ innerName (partner s) l ∧
  (session (innerGateway 100 s l) (innerGateway 100 (partner s) l)
    (innerTunnel s (partner s) l) (innerTunnel (partner s) s l)).protects = true ∧
  (session (innerGateway 100 (partner s) l) (innerGateway 100 s l)
    (innerTunnel (partner s) s l) (innerTunnel s (partner s) l)).protects = true

instance (s l : Nat) : Decidable (Good s l) := by unfold Good; infer_instance

theorem all_good : ∀ s ∈ numbers 100, ∀ l ∈ numbers 100, Good s l := by
  native_decide

theorem gateway_mem {s l : Nat} (hs : s ∈ numbers 100) (hl : l ∈ numbers 100) :
    innerGateway 100 s l ∈ configs 100 100 := by
  unfold configs
  rw [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩

theorem tunnel_mem {s t l : Nat} (ht : t ∈ otherSites 100 s) :
    (s!"Tunnel{t}", innerTunnel s t l) ∈ (innerGateway 100 s l).ipsecPeerConfigs := by
  simp only [innerGateway, gateway, List.map_map]
  rw [List.mem_toArray, List.mem_map]
  exact ⟨t, ht, rfl⟩

theorem other_mem {s t : Nat} (h : t ∈ otherSites 100 s) : t ∈ numbers 100 :=
  (List.mem_filter.mp h).1

theorem other_ne {s t : Nat} (h : t ∈ otherSites 100 s) : t ≠ s := by
  have := (List.mem_filter.mp h).2
  simpa using this

end Sol

open Sol in
theorem same_level_tunnels :
    SameLevelTunnels (configs 100 100) (innerNetworks 100 100) := by
  intro a ha
  unfold innerNetworks at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨s, hs, ha⟩ := ha
  rw [List.mem_map] at ha
  obtain ⟨l, hl, rfl⟩ := ha
  obtain ⟨h1, h2, hne, hp1, hp2⟩ := all_good s hs l hl
  have ht := other_mem h1
  refine ⟨{ gateway := innerName (partner s) l, site := partner s, level := l }, ?_,
    other_ne h1, rfl, ?_⟩
  · unfold innerNetworks
    rw [List.mem_flatMap]
    exact ⟨partner s, ht, List.mem_map_of_mem hl⟩
  · exact ⟨_, mem_topology (gateway_mem hs hl) (tunnel_mem h1) (gateway_mem ht hl)
        (tunnel_mem h2) rfl rfl hne rfl,
      _, mem_topology (gateway_mem ht hl) (tunnel_mem h2) (gateway_mem hs hl)
        (tunnel_mem h1) rfl rfl (Ne.symm hne) rfl,
      rfl, rfl, rfl, rfl, hp1, hp2⟩

end Company
