import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem repr_inj {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have h' := congrArg String.toList h
  rw [Nat.toList_repr, Nat.toList_repr] at h'
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h'
  simpa using this

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  unfold innerName at h
  simp [toString] at h
  exact repr_inj h

theorem find_map {α : Type} {L : List Nat} {t : Nat} (ht : t ∈ L) (g : Nat → String × α)
    (hg : ∀ u, (g u).1 = (g t).1 → u = t) :
    NameMap.find? (L.map g).toArray (g t).1 = some (g t).2 := by
  induction L with
  | nil => simp at ht
  | cons u L ih =>
    by_cases hu : u = t
    · subst hu; simp [NameMap.find?]
    · have ht' : t ∈ L := by simp at ht; rcases ht with h | h; exact absurd h.symm hu; exact h
      have := ih ht'
      have hne : ((g u).1 == (g t).1) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun h => hu (hg u h)
      unfold NameMap.find? at this ⊢
      simp only [List.map_cons, List.find?_toArray, List.find?_cons, hne] at this ⊢
      exact this

def peer (s t : Nat) : Peer :=
  { hostname := innerName t 1, address := innerAddress t 1
    key := s!"level1-{min s t}-{max s t}" }

theorem pol {sites s t : Nat} (ht : t ∈ otherSites sites s) :
    (innerGateway sites s 1).ikePhase1Policies.find? ("TO-" ++ innerName t 1)
      = some (ikePolicy (peer s t)) := by
  unfold innerGateway gateway
  simp only [List.map_map]
  exact find_map ht (fun u => ("TO-" ++ innerName u 1, ikePolicy (peer s u)))
    (fun u h => innerName_inj ((String.append_right_inj _).1 h))

theorem peer_key (s t : Nat) : (peer s t).key = (peer t s).key := by
  simp only [peer, Nat.min_comm s t, Nat.max_comm s t]

theorem sess {sites s t : Nat} (hst : t ∈ otherSites sites s) (hts : s ∈ otherSites sites t) :
    (session (innerGateway sites s 1) (innerGateway sites t 1)
      (tunnel innerProfile (innerAddress s 1) t (peer s t))
      (tunnel innerProfile (innerAddress t 1) s (peer t s))).protects = true := by
  have h1 := pol hst
  have h2 := pol hts
  simp only [peer] at h1 h2
  rw [Nat.min_comm t s, Nat.max_comm t s] at h2
  have p1 : ∀ u, (innerGateway sites u 1).ikePhase1Proposals = #[(ike.name, ike)] := fun _ => rfl
  have p2 : ∀ u, (innerGateway sites u 1).ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })] := fun _ => rfl
  have p3 : ∀ u, (innerGateway sites u 1).ipsecPhase2Proposals =
      #[(innerProfile.transformSet, innerProfile.esp)] := fun _ => rfl
  generalize toString "level1-" ++ toString (min s t) ++ toString "-" ++ toString (max s t) = k at h1 h2
  simp only [session, tunnel, responderPolicy, peer, Option.bind, h1, h2, p1, p2, p3, ikePolicy, preSharedKey, keysMatch, matchingIkeProposal, matchingIpsecProposal]
  simp only [beq_self_eq_true]
  native_decide

theorem mem_configs {sites s : Nat} (hs : s ∈ numbers sites) :
    innerGateway sites s 1 ∈ configs sites 1 := by
  unfold configs
  simp only [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map.2 ⟨1, by decide, rfl⟩)⟩

theorem mem_peers {sites s t : Nat} (hs : s ∈ numbers sites) (ht : t ∈ otherSites sites s) :
    ((⟨innerName s 1, s!"Tunnel{t}"⟩ : PeerId), innerGateway sites s 1,
      tunnel innerProfile (innerAddress s 1) t (peer s t)) ∈ peers (configs sites 1) := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨_, mem_configs hs, ?_⟩
  rw [Array.mem_map]
  refine ⟨(s!"Tunnel{t}", tunnel innerProfile (innerAddress s 1) t (peer s t)), ?_, rfl⟩
  unfold innerGateway gateway
  simp only [List.mem_toArray, List.map_map]
  exact List.mem_map.2 ⟨t, ht, rfl⟩

theorem mem_topology {sites s t : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : t ∈ otherSites sites s) (hts : s ∈ otherSites sites t) (hne : s ≠ t) :
    ({ initiator := ⟨innerName s 1, s!"Tunnel{t}"⟩, responder := ⟨innerName t 1, s!"Tunnel{s}"⟩
       session := session (innerGateway sites s 1) (innerGateway sites t 1)
         (tunnel innerProfile (innerAddress s 1) t (peer s t))
         (tunnel innerProfile (innerAddress t 1) s (peer t s)) } : Edge)
      ∈ topology (configs sites 1) := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hs hst, ?_⟩
  simp only [tunnel]
  rw [Array.mem_map]
  refine ⟨((⟨innerName t 1, s!"Tunnel{s}"⟩ : PeerId), innerGateway sites t 1,
    tunnel innerProfile (innerAddress t 1) s (peer t s)), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers ht hts, ?_⟩
  simp [tunnel]
  refine ⟨rfl, fun h _ => ?_⟩
  exact hne (innerName_inj h).symm

theorem mem_numbers {n u : Nat} : u ∈ numbers n ↔ 1 ≤ u ∧ u ≤ n := by
  unfold numbers
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨u - 1, by omega, by omega⟩

theorem mem_otherSites {n s u : Nat} : u ∈ otherSites n s ↔ u ∈ numbers n ∧ u ≠ s := by
  unfold otherSites
  simp

theorem same_level_tunnels (sites : Nat) (h : 2 ≤ sites) :
    SameLevelTunnels (configs sites 1) (innerNetworks sites 1) := by
  intro a ha
  unfold innerNetworks at ha
  simp only [List.mem_flatMap] at ha
  obtain ⟨s, hs, ha⟩ := ha
  have h1 : numbers 1 = [1] := rfl
  rw [h1] at ha
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
  subst ha
  let t := if s = 1 then 2 else 1
  have hs' := mem_numbers.1 hs
  have ht : t ∈ numbers sites := mem_numbers.2 (by simp only [t]; split <;> omega)
  have hne : s ≠ t := by simp only [t]; split <;> omega
  have hst : t ∈ otherSites sites s := mem_otherSites.2 ⟨ht, Ne.symm hne⟩
  have hts : s ∈ otherSites sites t := mem_otherSites.2 ⟨hs, hne⟩
  refine ⟨{ gateway := innerName t 1, site := t, level := 1 }, ?_, Ne.symm hne, rfl, ?_⟩
  · unfold innerNetworks
    simp only [List.mem_flatMap]
    exact ⟨t, ht, by rw [h1]; simp⟩
  · exact ⟨_, mem_topology hs ht hst hts hne, _, mem_topology ht hs hts hst (Ne.symm hne),
      rfl, rfl, rfl, rfl, sess hst hts, sess hts hst⟩

end Company
