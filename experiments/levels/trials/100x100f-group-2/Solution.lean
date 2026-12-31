import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {configs : Array Configuration} {p : PeerId × Configuration × IpsecPeerConfig}
    (h : p ∈ peers configs) : p.2.1 ∈ configs ∧ p.2.1.hostname = p.1.host := by
  unfold peers at h
  simp only [Array.mem_flatMap, Array.mem_map] at h
  obtain ⟨c, hc, ⟨n, q⟩, _, rfl⟩ := h
  exact ⟨hc, rfl⟩

theorem mem_topology {configs : Array Configuration} {e : Edge} (he : e ∈ topology configs) :
    ∃ ic ∈ configs, ∃ rc ∈ configs, ∃ i r, ic.hostname = e.initiator.host ∧
      rc.hostname = e.responder.host ∧ e.session = session ic rc i r := by
  unfold topology at he
  simp only [Array.mem_flatMap] at he
  obtain ⟨⟨iId, ic, i⟩, hp, he⟩ := he
  have hp' := mem_peers hp
  split at he
  · simp only [Array.mem_map, Array.mem_filter] at he
    obtain ⟨⟨rId, rc, r⟩, ⟨hq, _⟩, rfl⟩ := he
    have hq' := mem_peers hq
    exact ⟨ic, hp'.1, rc, hq'.1, i, r, hp'.2, hq'.2, rfl⟩
  · simp at he

theorem matching_none {ic rc : Configuration} (mine theirs : Array String)
    (h : ∀ x ∈ ic.ikePhase1Proposals, ∀ y ∈ rc.ikePhase1Proposals, ikeCompatible x.2 y.2 = false) :
    matchingIkeProposal ic rc mine theirs = none := by
  unfold matchingIkeProposal
  simp only [Array.find?_eq_none, Array.any_eq_true', Array.mem_filterMap, NameMap.find?,
    Option.map_eq_some_iff]
  intro a ⟨_, _, x, hx, hxa⟩ ⟨b, ⟨_, _, y, hy, hyb⟩, hc⟩
  subst hxa hyb
  have := h x (Array.mem_of_find?_eq_some hx) y (Array.mem_of_find?_eq_some hy)
  simp_all

theorem session_protects {ic rc : Configuration} {i r : IpsecPeerConfig}
    (h : ∀ mine theirs, matchingIkeProposal ic rc mine theirs = none) :
    (session ic rc i r).protects = false := by
  unfold session
  simp only [h]
  split <;> (try split) <;> simp [Session.protects, Session.established]


/-- Every IKE proposal of `i3-2` is incompatible with every IKE proposal of any other gateway. -/
theorem ike_incompatible :
    (configs 100 100).all (fun ic => ic.hostname != "i3-2" || (configs 100 100).all fun rc =>
      rc.hostname == "i3-2" || ic.ikePhase1Proposals.all fun x =>
        rc.ikePhase1Proposals.all fun y => !ikeCompatible x.2 y.2) = true := by
  native_decide

/-- The only inner network whose gateway is `i3-2` is at site 3. -/
theorem gateway_i3_2 :
    (innerNetworks 100 100).all (fun b => b.gateway != "i3-2" || b.site == 3) = true := by
  native_decide

theorem mem_i3_2 : (⟨"i3-2", 3, 2⟩ : InnerNetwork Nat Nat) ∈ innerNetworks 100 100 := by
  native_decide

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels (configs 100 100) (innerNetworks 100 100) := by
  intro H
  obtain ⟨b, hb, _, _, e, he, _, _, hi, hr, _, _, hp, _⟩ := H _ mem_i3_2
  obtain ⟨ic, hic, rc, hrc, i, r, h1, h2, hs⟩ := mem_topology he
  have hb' : b.gateway ≠ "i3-2" := by
    have := List.all_eq_true.mp gateway_i3_2 b hb
    intro hg
    simp_all
  have hic' := Array.all_eq_true'.mp ike_incompatible ic hic
  have hicn : ic.hostname = "i3-2" := h1.trans hi
  have hrcn : rc.hostname ≠ "i3-2" := h2.trans hr ▸ hb'
  simp only [hicn, bne_self_eq_false, Bool.false_or] at hic'
  have hrc' := Array.all_eq_true'.mp hic' rc hrc
  have hrc' := ((Bool.or_eq_true _ _).mp hrc').resolve_left (by simpa using hrcn)
  simp only [Array.all_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true] at hrc'
  rw [hs, session_protects (fun _ _ => matching_none _ _ hrc')] at hp
  exact Bool.false_ne_true hp

end Company
