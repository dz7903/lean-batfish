import solution.Names
open LeanBatfish LeanBatfish.Ipsec

namespace Company

theorem list_find {α β : Type} (xs : List α) (key : α → String) (val : α → β) (a : α)
    (ha : a ∈ xs) (hinj : ∀ b ∈ xs, key b = key a → b = a) :
    (List.find? (fun p => p.fst == key a) (xs.map fun b => (key b, val b))).map (·.snd)
      = some (val a) := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases hx : key x = key a
    · have := hinj x (by simp) hx; subst this; simp
    · have hx' : (key x == key a) = false := by simpa using hx
      simp only [hx']
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · subst h; exact absurd rfl hx
        · exact h
      exact ih ha' (fun b hb => hinj b (List.mem_cons_of_mem _ hb))

theorem nameMap_find {α β : Type} (xs : List α) (key : α → String) (val : α → β) (a : α)
    (ha : a ∈ xs) (hinj : ∀ b ∈ xs, key b = key a → b = a) :
    NameMap.find? (xs.map fun b => (key b, val b)).toArray (key a) = some (val a) := by
  simp only [NameMap.find?, List.find?_toArray]
  exact list_find xs key val a ha hinj

theorem mem_otherSites {sites s t : Nat} : t ∈ otherSites sites s ↔ 1 ≤ t ∧ t ≤ sites ∧ t ≠ s := by
  simp only [otherSites, numbers, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, h1, rfl⟩, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨t - 1, by omega, by omega⟩, h3⟩

def innerPeer (s l t : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l, key := innerKey s l t }

theorem innerGateway_eq (sites s l : Nat) : innerGateway sites s l =
    gateway (innerName s l) (innerAddress s l) innerProfile
      ((otherSites sites s).map fun t => (t, innerPeer s l t)) := rfl

theorem policy_find (sites s t l : Nat) (ht : t ∈ otherSites sites s) :
    (innerGateway sites s l).ikePhase1Policies.find? ("TO-" ++ innerName t l)
      = some (ikePolicy (innerPeer s l t)) := by
  rw [innerGateway_eq]
  simp only [gateway, List.map_map]
  exact nameMap_find (otherSites sites s) (fun u => "TO-" ++ innerName u l)
    (fun u => ikePolicy (innerPeer s l u)) t ht (fun b _ hb => by
      have := congrArg String.toList hb
      simp [innerName, Nat.toString_eq_repr, Nat.toList_repr] at this
      exact toDigits_inj this)

theorem session_protects (sites s t l : Nat) (hs : s ∈ otherSites sites t)
    (ht : t ∈ otherSites sites s) (hkey : innerKey s l t = innerKey t l s) :
    (session (innerGateway sites s l) (innerGateway sites t l)
      (tunnel innerProfile (innerAddress s l) t (innerPeer s l t))
      (tunnel innerProfile (innerAddress t l) s (innerPeer t l s))).protects = true := by
  have h1 := policy_find sites s t l ht
  have h2 := policy_find sites t s l hs
  have e1 : (innerPeer s l t).hostname = innerName t l := rfl
  have e2 : (innerPeer t l s).hostname = innerName s l := rfl
  simp only [session, tunnel, responderPolicy, Option.bind, e1, e2, h1, h2]
  have k : keysMatch (ikePolicy (innerPeer s l t)).ikePhase1Key.get! (ikePolicy (innerPeer t l s)).ikePhase1Key.get! = true := by
    simp [keysMatch, ikePolicy, preSharedKey, innerPeer, hkey]
  simp only [ikePolicy, Option.get!] at k
  simp only [ikePolicy, k]
  simp [innerGateway_eq, gateway, Session.protects, Session.established, matchingIkeProposal,
    matchingIpsecProposal, NameMap.find?, ike, ikeCompatible, innerProfile,
    IpsecPhase2Proposal.encrypts]


theorem mem_numbers {n s : Nat} : s ∈ numbers n ↔ 1 ≤ s ∧ s ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, h1, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨s - 1, by omega, by omega⟩

theorem mem_configs {sites levels s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway sites s l ∈ configs sites levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

theorem mem_peers {cs : Array Configuration} {c : Configuration} {name : String}
    {p : IpsecPeerConfig} (hc : c ∈ cs) (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name } : PeerId), c, p) ∈ peers cs := by
  simp only [peers, Array.mem_flatMap, Array.mem_map]
  exact ⟨c, hc, (name, p), hp, rfl⟩

theorem mem_tunnels {sites s t l : Nat} (ht : t ∈ otherSites sites s) :
    (s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t (innerPeer s l t))
      ∈ (innerGateway sites s l).ipsecPeerConfigs := by
  rw [innerGateway_eq]
  simp only [gateway, List.map_map, List.mem_toArray, List.mem_map]
  exact ⟨t, ht, rfl⟩

theorem edge_mem {sites levels s t l : Nat} (hs : s ∈ numbers sites) (ht' : t ∈ numbers sites)
    (hl : l ∈ numbers levels) (ht : t ∈ otherSites sites s) :
    ({ initiator := { host := innerName s l, name := s!"Tunnel{t}" }
       responder := { host := innerName t l, name := s!"Tunnel{s}" }
       session := session (innerGateway sites s l) (innerGateway sites t l)
        (tunnel innerProfile (innerAddress s l) t (innerPeer s l t))
        (tunnel innerProfile (innerAddress t l) s (innerPeer t l s)) } : Edge)
      ∈ topology (configs sites levels) := by
  have hst : s ≠ t := fun h => (mem_otherSites.mp ht).2.2 h.symm
  have hs2 : s ∈ otherSites sites t := mem_otherSites.mpr
    ⟨(mem_numbers.mp hs).1, (mem_numbers.mp hs).2, hst⟩
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨_, mem_peers (mem_configs hs hl) (mem_tunnels ht), ?_⟩
  simp only [tunnel, innerPeer, Array.mem_map, Array.mem_filter]
  refine ⟨_, ⟨mem_peers (mem_configs ht' hl) (mem_tunnels hs2), ?_⟩, rfl⟩
  have hn : innerName t l ≠ innerName s l := fun h => hst (innerName_inj h).symm
  simp [tunnel, innerGateway_eq, gateway, hn]

theorem tunnelSetup {sites levels s t l : Nat} (hs : s ∈ numbers sites) (ht' : t ∈ numbers sites)
    (hl : l ∈ numbers levels) (hst : s ≠ t) (hkey : innerKey s l t = innerKey t l s) :
    TunnelSetup (configs sites levels) (innerName s l) (innerName t l) := by
  have ht : t ∈ otherSites sites s :=
    mem_otherSites.mpr ⟨(mem_numbers.mp ht').1, (mem_numbers.mp ht').2, fun h => hst h.symm⟩
  have hs2 : s ∈ otherSites sites t :=
    mem_otherSites.mpr ⟨(mem_numbers.mp hs).1, (mem_numbers.mp hs).2, hst⟩
  exact ⟨_, edge_mem hs ht' hl ht, _, edge_mem ht' hs hl hs2, rfl, rfl, rfl, rfl,
    session_protects sites s t l hs2 ht hkey, session_protects sites t s l ht hs2 hkey.symm⟩

theorem same_level_tunnels (sites levels : Nat) (h : 3 ≤ sites) :
    SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  let t := if s = 2 then 1 else 2
  have ht : t ∈ numbers sites := mem_numbers.mpr (by simp only [t]; split <;> omega)
  have hst : s ≠ t := by simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t l, site := t, level := l },
    by simp only [innerNetworks, List.mem_flatMap, List.mem_map]; exact ⟨t, ht, l, hl, rfl⟩,
    fun h => hst h.symm, rfl, ?_⟩
  apply tunnelSetup hs ht hl hst
  simp only [innerKey, t]
  split <;> split <;> first | omega | simp_all [Nat.min_comm, Nat.max_comm]

end Company
