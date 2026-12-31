import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-! ## The topology without computing it -/

theorem mem_peers {configs : Array Configuration} {c : Configuration} (hc : c ∈ configs)
    {name : String} {p : IpsecPeerConfig} (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name } : PeerId), c, p) ∈ peers configs := by
  unfold peers
  simp only [Array.mem_flatMap, Array.mem_map]
  exact ⟨c, hc, (name, p), hp, rfl⟩

theorem mem_topology {configs : Array Configuration} {iId rId : PeerId} {ic rc : Configuration}
    {i r : IpsecPeerConfig} {dst : Ip} {pol : Option String}
    (hi : (iId, ic, i) ∈ peers configs) (hr : (rId, rc, r) ∈ peers configs)
    (hk : i.kind = .static (some dst) pol) (ha : r.localAddress = dst) (hne : rId ≠ iId)
    (ht : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    ({ initiator := iId, responder := rId, session := session ic rc i r } : Edge) ∈ topology configs := by
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨(iId, ic, i), hi, ?_⟩
  simp only [hk, Array.mem_map, Array.mem_filter]
  refine ⟨(rId, rc, r), ⟨hr, ?_⟩, rfl⟩
  simp [ha, hne, ht]

/-! ## The local check -/

def innerPeer (s l t m : Nat) : Peer :=
  { hostname := innerName t m, address := innerAddress t m, key := innerKey s l t m }

def pairOk (s l t m n n' : Nat) : Bool :=
  let i := tunnel innerProfile (innerAddress s l) (n + 1) (innerPeer s l t m)
  let r := tunnel innerProfile (innerAddress t m) (n' + 1) (innerPeer t m s l)
  (session (innerGateway s l) (innerGateway t m) i r).protects &&
    (session (innerGateway t m) (innerGateway s l) r i).protects

def good (s l : Nat) : Bool :=
  (peersOf s l).zipIdx.any fun ((t, m), n) =>
    t != s && m == l && 1 ≤ t && t ≤ sites && innerName s l != innerName t m &&
      (peersOf t m).zipIdx.any fun ((s', l'), n') => s' == s && l' == l && pairOk s l t m n n'

def allGood : Bool := (numbers sites).all fun s => (numbers levels).all fun l => good s l

theorem allGood_eq : allGood = true := by native_decide

/-! ## Soundness of the check -/

theorem mem_numbers {k n : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n) : k ∈ numbers n := by
  simp only [numbers, List.mem_map, List.mem_range]
  exact ⟨k - 1, by omega, by omega⟩

theorem innerGateway_mem {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway s l ∈ configs := by
  simp only [configs, List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩

theorem tunnel_mem {s l t m n : Nat} (h : ((t, m), n) ∈ (peersOf s l).zipIdx) :
    (s!"Tunnel{n + 1}", tunnel innerProfile (innerAddress s l) (n + 1) (innerPeer s l t m)) ∈
      (innerGateway s l).ipsecPeerConfigs := by
  simp only [innerGateway, gateway, List.mem_toArray, List.map_map]
  exact List.mem_map.2 ⟨_, h, rfl⟩

theorem hostname_eq (s l : Nat) : (innerGateway s l).hostname = innerName s l := rfl

theorem tunnel_kind (pr : Profile) (a : Ip) (n : Nat) (p : Peer) :
    (tunnel pr a n p).kind = .static (some p.address) (some ("TO-" ++ p.hostname)) := rfl

theorem tunnel_local (pr : Profile) (a : Ip) (n : Nat) (p : Peer) : (tunnel pr a n p).localAddress = a := rfl

theorem tunnel_isSome (pr : Profile) (a b : Ip) (n k : Nat) (p q : Peer) :
    (tunnel pr a n p).tunnelInterface.isSome = (tunnel pr b k q).tunnelInterface.isSome := rfl

theorem innerPeer_address (s l t m : Nat) : (innerPeer s l t m).address = innerAddress t m := rfl

theorem tunnelSetup_of_good {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels)
    (hg : good s l = true) :
    ∃ t ∈ numbers sites, t ≠ s ∧ TunnelSetup configs (innerName s l) (innerName t l) := by
  simp only [good, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq] at hg
  obtain ⟨⟨⟨t, m⟩, n⟩, hmem, ⟨⟨⟨⟨hts, hm⟩, ht1⟩, ht2⟩, hname⟩, ⟨⟨⟨s', l'⟩, n'⟩, hmem', ⟨hs', hl'⟩, hok⟩⟩ := hg
  dsimp only at hm ht1 ht2 hts hname hmem' hs' hl' hok
  subst m s' l'
  have ht : t ∈ numbers sites := mem_numbers ht1 ht2
  simp only [pairOk, Bool.and_eq_true] at hok
  have hA := mem_peers (innerGateway_mem hs hl) (tunnel_mem hmem)
  have hB := mem_peers (innerGateway_mem ht hl) (tunnel_mem hmem')
  have hne : innerName t l ≠ innerName s l := fun h => hname h.symm
  have e1 := mem_topology hA hB (tunnel_kind _ _ _ _) (innerPeer_address s l t l).symm
    (fun h => hne (by simpa only [hostname_eq] using congrArg PeerId.host h)) (tunnel_isSome ..)
  have e2 := mem_topology hB hA (tunnel_kind _ _ _ _) (innerPeer_address t l s l).symm
    (fun h => hname (by simpa only [hostname_eq] using congrArg PeerId.host h)) (tunnel_isSome ..)
  exact ⟨t, ht, hts, _, e1, _, e2, rfl, rfl, rfl, rfl, hok.1, hok.2⟩

theorem same_level_tunnels :
    SameLevelTunnels configs innerNetworks := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have hg : good s l = true := by
    have := allGood_eq
    simp only [allGood, List.all_eq_true] at this
    exact this s hs l hl
  obtain ⟨t, ht, hts, h⟩ := tunnelSetup_of_good hs hl hg
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, hts, rfl, h⟩
  simp only [innerNetworks, List.mem_flatMap, List.mem_map]
  exact ⟨t, ht, l, hl, rfl⟩

end Company
