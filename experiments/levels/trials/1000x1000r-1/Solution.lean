import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The peer configuration `pi` of `g`, as initiator, is paired with `pr` of `h` and the session encrypts. -/
def tunnelOk (g h : Configuration) (pi pr : String × IpsecPeerConfig) : Bool :=
  match pi.2.kind with
  | .static (some dst) _ =>
    pr.2.localAddress == dst && pi.2.tunnelInterface.isSome == pr.2.tunnelInterface.isSome &&
      (session g h pi.2 pr.2).protects
  | _ => false

def pairOk (g h : Configuration) : Bool :=
  g.hostname != h.hostname && g.ipsecPeerConfigs.any fun pi => h.ipsecPeerConfigs.any fun pr =>
    tunnelOk g h pi pr && tunnelOk h g pr pi

def check : Bool :=
  (numbers sites).all fun s => (numbers levels).all fun l => (peersOf s l).any fun (t, m) =>
    t != s && m == l && 1 ≤ t && t ≤ 1000 && pairOk (innerGateway s l) (innerGateway t m)

theorem check_true : check = true := by native_decide

theorem mem_peers {cs : Array Configuration} {c : Configuration} {p : String × IpsecPeerConfig}
    (hc : c ∈ cs) (hp : p ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name := p.1 } : PeerId), c, p.2) ∈ peers cs := by
  unfold peers
  rw [Array.mem_flatMap]
  exact ⟨c, hc, Array.mem_map.2 ⟨p, hp, rfl⟩⟩

theorem mem_topology {cs : Array Configuration} {c d : Configuration} {pi pr : String × IpsecPeerConfig}
    (hc : c ∈ cs) (hd : d ∈ cs) (hpi : pi ∈ c.ipsecPeerConfigs) (hpr : pr ∈ d.ipsecPeerConfigs)
    (hne : c.hostname ≠ d.hostname) (hok : tunnelOk c d pi pr = true) :
    ({ initiator := { host := c.hostname, name := pi.1 }, responder := { host := d.hostname, name := pr.1 },
       session := session c d pi.2 pr.2 } : Edge) ∈ topology cs := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hc hpi, ?_⟩
  unfold tunnelOk at hok
  split at hok
  next dst pol heq =>
    simp only [heq]
    rw [Array.mem_map]
    refine ⟨(({ host := d.hostname, name := pr.1 } : PeerId), d, pr.2), ?_, rfl⟩
    rw [Array.mem_filter]
    refine ⟨mem_peers hd hpr, ?_⟩
    simp only [Bool.and_eq_true] at hok ⊢
    refine ⟨⟨hok.1.1, ?_⟩, hok.1.2⟩
    simp only [bne_iff_ne, ne_eq]
    intro h
    exact hne (congrArg PeerId.host h).symm
  next => exact absurd hok (by simp)

theorem tunnelSetup_of_pairOk {cs : Array Configuration} {c d : Configuration}
    (hc : c ∈ cs) (hd : d ∈ cs) (h : pairOk c d = true) :
    TunnelSetup cs c.hostname d.hostname := by
  unfold pairOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true'] at h
  obtain ⟨hne, pi, hpi, pr, hpr, h1, h2⟩ := h
  refine ⟨_, mem_topology hc hd hpi hpr hne h1, _, mem_topology hd hc hpr hpi (Ne.symm hne) h2,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold tunnelOk at h1; split at h1 <;> simp_all
  · unfold tunnelOk at h2; split at h2 <;> simp_all

theorem mem_numbers {n k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n) : k ∈ numbers n := by
  unfold numbers
  rw [List.mem_map]
  exact ⟨k - 1, List.mem_range.2 (by omega), by omega⟩

theorem innerGateway_mem {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway s l ∈ configs := by
  unfold configs
  rw [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)⟩

theorem same_level_tunnels :
    SameLevelTunnels configs innerNetworks := by
  intro a ha
  unfold innerNetworks at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨s, hs, ha⟩ := ha
  rw [List.mem_map] at ha
  obtain ⟨l, hl, rfl⟩ := ha
  have hc := check_true
  unfold check at hc
  rw [List.all_eq_true] at hc
  have hc := hc s hs
  rw [List.all_eq_true] at hc
  have hc := hc l hl
  rw [List.any_eq_true] at hc
  obtain ⟨⟨t, m⟩, -, hc⟩ := hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hts, rfl⟩, ht1⟩, ht2⟩, hp⟩ := hc
  have ht : t ∈ numbers sites := mem_numbers ht1 ht2
  refine ⟨{ gateway := innerName t m, site := t, level := m }, ?_, hts, rfl, ?_⟩
  · unfold innerNetworks
    exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨m, hl, rfl⟩⟩
  · exact tunnelSetup_of_pairOk (innerGateway_mem hs hl) (innerGateway_mem ht hl) hp

end Company
