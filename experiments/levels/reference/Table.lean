import spec.Model

/-! The reference proof for the random networks that are given by a table (`100x100r`, `1000x1000r`): the
partner of a gateway is the first of its own ten peers at its level and another site; one evaluation over
the gateways checks this pair, and the rest is proved. Never given to agents. -/

namespace Company.Reference

open LeanBatfish Ipsec

theorem mem_peers {configs : Array Configuration} {c : Configuration} {n : String} {p : IpsecPeerConfig}
    (hc : c ∈ configs) (hp : (n, p) ∈ c.ipsecPeerConfigs) :
    ((⟨c.hostname, n⟩ : PeerId), c, p) ∈ Ipsec.peers configs :=
  Array.mem_flatMap.2 ⟨c, hc, Array.mem_map.2 ⟨_, hp, rfl⟩⟩

theorem mem_topology {configs : Array Configuration} {c d : Configuration} {n m : String} {i r : IpsecPeerConfig}
    {dst : Ip} {pol : Option String} (hc : c ∈ configs) (hi : (n, i) ∈ c.ipsecPeerConfigs) (hd : d ∈ configs)
    (hr : (m, r) ∈ d.ipsecPeerConfigs) (hk : i.kind = .static (some dst) pol)
    (h : (r.localAddress == dst && (⟨d.hostname, m⟩ : PeerId) != ⟨c.hostname, n⟩ &&
      i.tunnelInterface.isSome == r.tunnelInterface.isSome) = true) :
    (⟨⟨c.hostname, n⟩, ⟨d.hostname, m⟩, session c d i r⟩ : Edge) ∈ topology configs := by
  refine Array.mem_flatMap.2 ⟨_, mem_peers hc hi, ?_⟩
  simp only [hk]
  exact Array.mem_map.2 ⟨_, Array.mem_filter.2 ⟨mem_peers hd hr, h⟩, rfl⟩

/-- The ends of a gateway toward an address. -/
def endsTo (c : Configuration) (a : Ip) : Array (String × IpsecPeerConfig) :=
  c.ipsecPeerConfigs.filter fun (_, p) => match p.kind with | .static (some d) _ => d == a | _ => false

/-- Two gateways have two ends that name each other's address, and the sessions between them encrypt. -/
def joined (c d : Configuration) (a b : Ip) : Bool :=
  c.hostname != d.hostname && (endsTo c b).any fun (_, i) => i.localAddress == a && i.tunnelInterface.isSome &&
    (endsTo d a).any fun (_, r) => r.localAddress == b && r.tunnelInterface.isSome &&
      (session c d i r).protects && (session d c r i).protects

theorem tunnelSetup {configs : Array Configuration} {c d : Configuration} {a b : Ip} (hc : c ∈ configs) (hd : d ∈ configs)
    (h : joined c d a b = true) : TunnelSetup configs c.hostname d.hostname := by
  simp only [joined, endsTo, Bool.and_eq_true, Array.any_eq_true', bne_iff_ne, beq_iff_eq, Array.mem_filter] at h
  obtain ⟨hne, ⟨n, i⟩, ⟨hi, hib⟩, ⟨hia, hit⟩, ⟨m, r⟩, ⟨hr, hra⟩, ⟨⟨hrb, hrt⟩, h1⟩, h2⟩ := h
  dsimp only at hib hra hia hit hrb hrt h1 h2
  split at hib <;> first | (simp at hib; done) | skip
  split at hra <;> first | (simp at hra; done) | skip
  rename_i _ d1 p1 hk1 _ d2 p2 hk2
  simp only [beq_iff_eq] at hib hra
  subst hib hra
  exact ⟨_, mem_topology hc hi hd hr hk1 (by simp [hrb, hit, hrt, Ne.symm hne]),
    _, mem_topology hd hr hc hi hk2 (by simp [hia, hit, hrt, hne]), rfl, rfl, rfl, rfl, h1, h2⟩

def partner (s l : Nat) : Option (Nat × Nat) := (peersOf s l).find? fun (t, m) => m == l && t != s

def check (s l : Nat) : Bool :=
  match partner s l with
  | some (t, m) => m == l && t != s && decide (1 ≤ t ∧ t ≤ sites) &&
      joined (innerGateway s l) (innerGateway t l) (innerAddress s l) (innerAddress t l)
  | none => false

theorem check_all : (List.range sites).all (fun s => (List.range levels).all fun l => check (s + 1) (l + 1)) = true := by
  native_decide

theorem mem_configs {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) : innerGateway s l ∈ configs :=
  List.mem_toArray.2 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩)

theorem same_level_tunnels : SameLevelTunnels configs innerNetworks := by
  intro a ha
  obtain ⟨s, hs, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  have h : check s l = true := by
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact List.all_eq_true.1 (List.all_eq_true.1 check_all s' hs') l' hl'
  unfold check at h
  split at h <;> first | (simp at h; done) | skip
  rename_i t m _
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, hts⟩, h1, h2⟩, hj⟩ := h
  have ht : t ∈ numbers sites := List.mem_map.2 ⟨t - 1, List.mem_range.2 (by omega), by omega⟩
  exact ⟨⟨innerName t m, t, m⟩, List.mem_flatMap.2 ⟨t, ht, List.mem_map_of_mem hl⟩, hts, rfl,
    tunnelSetup (mem_configs hs hl) (mem_configs ht hl) hj⟩

end Company.Reference
