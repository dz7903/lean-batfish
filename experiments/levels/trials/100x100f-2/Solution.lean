import spec.Model
import solution.Topology

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The site whose gateway of the same level we pair site `s` with. -/
def partner (s : Nat) : Nat := if s = 1 then 2 else 1

/-- The peer that the inner gateway of level `l` at site `s` has for site `t`. -/
def innerPeer (s l t : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

/-- What is checked by evaluation, for the inner gateway of level `l` at site `s`. -/
def check (s l : Nat) : Bool :=
  let t := partner s
  let g := innerGateway 100 s l
  let h := innerGateway 100 t l
  let i := tunnel innerProfile (innerAddress s l) t (innerPeer s l t)
  let r := tunnel innerProfile (innerAddress t l) s (innerPeer t l s)
  innerName s l != innerName t l && (session g h i r).protects && (session h g r i).protects

theorem check_all : (numbers 100).all (fun s => (numbers 100).all (check s)) = true := by
  native_decide

theorem mem_numbers {n k : Nat} : k ∈ numbers n ↔ 1 ≤ k ∧ k ≤ n := by
  unfold numbers
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have := List.mem_range.mp ha
    omega
  · intro h
    exact ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩

theorem partner_mem (s : Nat) : partner s ∈ numbers 100 := by
  rw [mem_numbers]
  unfold partner; split <;> omega

theorem partner_ne (s : Nat) : partner s ≠ s := by
  unfold partner; split <;> omega

theorem inner_mem_configs {s l : Nat} (hs : s ∈ numbers 100) (hl : l ∈ numbers 100) :
    innerGateway 100 s l ∈ configs 100 100 := by
  unfold configs
  rw [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩

theorem tunnel_mem {s l t : Nat} (ht : t ∈ numbers 100) (hts : t ≠ s) :
    (s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t (innerPeer s l t))
      ∈ (innerGateway 100 s l).ipsecPeerConfigs := by
  simp only [innerGateway, gateway]
  rw [List.mem_toArray, List.mem_map]
  refine ⟨(t, innerPeer s l t), ?_, rfl⟩
  rw [List.mem_map]
  refine ⟨t, ?_, rfl⟩
  unfold otherSites
  rw [List.mem_filter]
  exact ⟨ht, by simpa using hts⟩

theorem same_level_tunnels :
    SameLevelTunnels (configs 100 100) (innerNetworks 100 100) := by
  intro a ha
  unfold innerNetworks at ha
  obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
  have hc : check s l = true := by
    have := check_all
    rw [List.all_eq_true] at this
    exact List.all_eq_true.mp (this s hs) l hl
  have ht := partner_mem s
  refine ⟨{ gateway := innerName (partner s) l, site := partner s, level := l }, ?_,
    partner_ne s, rfl, ?_⟩
  · unfold innerNetworks
    exact List.mem_flatMap.mpr ⟨partner s, ht, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
  · simp only [check, Bool.and_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨hne, h1⟩, h2⟩ := hc
    exact Solution.tunnelSetup_of (inner_mem_configs hs hl) (inner_mem_configs ht hl)
      (tunnel_mem ht (partner_ne s)) (tunnel_mem hs (partner_ne s).symm) rfl rfl rfl rfl
      hne rfl h1 h2

end Company
