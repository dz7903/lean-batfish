import spec.Model

open LeanBatfish LeanBatfish.Ipsec

namespace Company

def A32 : Ip := innerAddress 3 2

def good (c : Configuration) : Bool :=
  if c.hostname == "i3-2" then
    c.ikePhase1Proposals.all (·.2.diffieHellmanGroup == some "GROUP5") &&
    c.ipsecPeerConfigs.all fun (_, p) => p.localAddress == A32 &&
      match p.kind with | .static (some d) _ => d != A32 | _ => false
  else c.ikePhase1Proposals.all (·.2.diffieHellmanGroup == some "GROUP14")

theorem allGood : (configs 100 100).all good = true := by native_decide

theorem find_mem {α} {m : NameMap α} {n : String} {v : α} (h : m.find? n = some v) :
    ∃ k, (k, v) ∈ m := by
  unfold NameMap.find? at h
  cases hf : Array.find? (fun (p : String × α) => p.1 == n) m with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    exact ⟨p.1, by have := Array.mem_of_find?_eq_some hf; cases p; simp_all⟩

theorem mem_filterMap_find {α} {m : NameMap α} {names : Array String} {v : α}
    (h : v ∈ names.filterMap m.find?) : ∃ k, (k, v) ∈ m := by
  rw [Array.mem_filterMap] at h
  obtain ⟨n, _, hn⟩ := h
  exact find_mem hn

theorem matching_none (ic rc : Configuration) (mine theirs : Array String)
    (hi : ic.ikePhase1Proposals.all (·.2.diffieHellmanGroup == some "GROUP5") = true)
    (hr : rc.ikePhase1Proposals.all (·.2.diffieHellmanGroup == some "GROUP14") = true) :
    matchingIkeProposal ic rc mine theirs = none := by
  unfold matchingIkeProposal
  simp only
  rw [Array.find?_eq_none]
  intro a ha
  obtain ⟨k, hk⟩ := mem_filterMap_find ha
  have ga := (Array.all_eq_true_iff_forall_mem.mp hi) _ hk
  simp only [Bool.not_eq_true, Array.any_eq_false']
  intro b hb
  obtain ⟨k', hk'⟩ := mem_filterMap_find hb
  have gb := (Array.all_eq_true_iff_forall_mem.mp hr) _ hk'
  simp at ga gb
  simp [ikeCompatible, ga, gb]

theorem session_not_protects (ic rc : Configuration) (i r : IpsecPeerConfig)
    (h : ∀ mine theirs, matchingIkeProposal ic rc mine theirs = none) :
    (session ic rc i r).protects = false := by
  unfold session
  simp only [Id.run]
  split
  · split
    · simp [h, Session.protects, Session.established, pure]
    · simp [Session.protects, Session.established, pure]
  · simp [Session.protects, Session.established, pure]

theorem mem_peers {C : Array Configuration} {x : PeerId × Configuration × IpsecPeerConfig}
    (h : x ∈ peers C) : x.2.1 ∈ C ∧ x.1.host = x.2.1.hostname ∧ (x.1.name, x.2.2) ∈ x.2.1.ipsecPeerConfigs := by
  unfold peers at h
  rw [Array.mem_flatMap] at h
  obtain ⟨c, hc, hx⟩ := h
  rw [Array.mem_map] at hx
  obtain ⟨⟨n, p⟩, hp, rfl⟩ := hx
  exact ⟨hc, rfl, hp⟩

theorem edge_not_protects (C : Array Configuration) (hC : C.all good = true)
    (e : Edge) (he : e ∈ topology C) (hh : e.initiator.host = "i3-2") :
    e.session.protects = false := by
  have hg := Array.all_eq_true_iff_forall_mem.mp hC
  unfold topology at he
  rw [Array.mem_flatMap] at he
  obtain ⟨⟨iId, ic, i⟩, hx, he⟩ := he
  obtain ⟨hic, hiId, hin⟩ := mem_peers hx
  simp only at hic hiId hin he
  split at he
  next dst _ hk =>
    rw [Array.mem_map] at he
    obtain ⟨⟨rId, rc, r⟩, hy, rfl⟩ := he
    rw [Array.mem_filter] at hy
    obtain ⟨hy, hcond⟩ := hy
    obtain ⟨hrc, _, hrn⟩ := mem_peers hy
    simp only at hrc hrn hh hcond ⊢
    have gi := hg ic hic
    have hname : ic.hostname = "i3-2" := hiId ▸ hh
    simp only [good, hname, beq_self_eq_true, ite_true, Bool.and_eq_true] at gi
    obtain ⟨gi5, gip⟩ := gi
    have gp := (Array.all_eq_true_iff_forall_mem.mp gip) _ hin
    simp only [hk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at gp
    obtain ⟨_, hd⟩ := gp
    have hrl : r.localAddress = dst := by simp at hcond; exact hcond.1.1
    apply session_not_protects
    intro mine theirs
    apply matching_none _ _ _ _ gi5
    have gr := hg rc hrc
    by_cases hrname : rc.hostname = "i3-2"
    · exfalso
      simp only [good, hrname, beq_self_eq_true, ite_true, Bool.and_eq_true] at gr
      have := (Array.all_eq_true_iff_forall_mem.mp gr.2) _ hrn
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact hd (hrl ▸ this.1)
    · simpa [good, hrname] using gr
  next => simp at he

theorem a_mem : ({ gateway := innerName 3 2, site := 3, level := 2 } : InnerNetwork Nat Nat) ∈
    innerNetworks 100 100 := by native_decide

theorem innerName32 : innerName 3 2 = "i3-2" := by decide

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels (configs 100 100) (innerNetworks 100 100) := by
  intro h
  obtain ⟨b, _, _, _, e, he, f, _, hei, _, _, _, hp, _⟩ := h _ a_mem
  rw [innerName32] at hei
  have := edge_not_protects _ allGood e he hei
  simp_all

end Company
