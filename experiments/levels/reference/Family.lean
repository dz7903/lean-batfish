import spec.Model
import solution.Plan
import Std.Data.String.ToNat

/-! The reference proof for any number of sites and levels, from the plan of
`LeanBatfishLib/Methods/SecurityLevels.lean` (copied to `solution/Plan.lean`). Never given to agents. -/

namespace Company.Reference

open LeanBatfish Ipsec

def plan : Plan Nat Nat where
  address a := innerAddress a.site a.level
  key a b := s!"level{a.level}-{min a.site b.site}-{max a.site b.site}"
  ike
  pfs := "GROUP14"
  esp := innerProfile.esp

theorem repr_toList_dash (n : Nat) : '-' ∉ n.repr.toList := fun hm => by
  have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by omega) (by omega) (by simpa [Nat.repr] using hm)
  simp [Char.isDigit] at this

theorem split : ∀ {x x' y y' : List Char}, '-' ∉ x → '-' ∉ x' → x ++ '-' :: y = x' ++ '-' :: y' → x = x' := by
  intro x
  induction x with
  | nil => intro x' y y' _ hx' h; cases x' <;> simp_all
  | cons c x ih =>
    intro x' y y' hx hx' h
    cases x' with
    | nil => simp_all
    | cons c' x' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih (by simp_all) (by simp_all) h]

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  have h := congrArg String.toList h
  simp only [innerName, toString, String.toList_append] at h
  exact Nat.repr_injective (String.toList_inj.mp
    (split (y := l.repr.toList) (y' := l.repr.toList) (repr_toList_dash s) (repr_toList_dash t) (by simpa using h)))

theorem mem_inner {S L : Nat} {a : InnerNetwork Nat Nat} (h : a ∈ innerNetworks S L) :
    a.site ∈ numbers S ∧ a.level ∈ numbers L ∧ a.gateway = innerName a.site a.level := by
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at h
  obtain ⟨s, hs, l, hl, rfl⟩ := h
  exact ⟨hs, hl, rfl⟩

theorem find_policy {l t : Nat} (key : Nat → String) : ∀ {ts : List Nat}, t ∈ ts →
    NameMap.find? (ts.map fun t => ("TO-" ++ innerName t l, ikePolicy ⟨innerName t l, innerAddress t l, key t⟩)).toArray
      ("TO-" ++ innerName t l) = some (ikePolicy ⟨innerName t l, innerAddress t l, key t⟩)
  | u :: ts, h => by
    by_cases hu : u = t
    · subst hu; simp [NameMap.find?]
    · have := find_policy (l := l) key (List.mem_of_ne_of_mem (Ne.symm hu) h)
      have hne : innerName u l ≠ innerName t l := fun h => hu (innerName_inj h)
      simpa [NameMap.find?, hne] using this

theorem follows {S L : Nat} {a : InnerNetwork Nat Nat} (ha : a ∈ innerNetworks S L) :
    plan.Follows (innerNetworks S L) (innerGateway S a.site a.level) a := by
  obtain ⟨_, _, hg⟩ := mem_inner ha
  refine ⟨hg.symm, fun b hb hsite hlevel => ?_⟩
  obtain ⟨hs, _, hgb⟩ := mem_inner hb
  have ht : b.site ∈ otherSites S a.site := by simp [otherSites, hs, Ne.symm hsite]
  have hpol := find_policy (l := a.level) (fun t => s!"level{a.level}-{min a.site t}-{max a.site t}") ht
  have hfind : (innerGateway S a.site a.level).ikePhase1Policies.find? ("TO-" ++ innerName b.site a.level) =
      some (ikePolicy ⟨innerName b.site a.level, innerAddress b.site a.level,
        s!"level{a.level}-{min a.site b.site}-{max a.site b.site}"⟩) := by
    simpa only [innerGateway, gateway, List.map_map, Function.comp_def] using hpol
  refine ⟨(s!"Tunnel{b.site}", tunnel innerProfile (innerAddress a.site a.level) b.site
      ⟨innerName b.site a.level, innerAddress b.site a.level,
        s!"level{a.level}-{min a.site b.site}-{max a.site b.site}"⟩), ?_, rfl, rfl,
    ⟨"TO-" ++ innerName b.site a.level, ?_, _, hfind, ⟨_, rfl, rfl, rfl⟩, ike.name, by simp [ikePolicy], ?_⟩,
    ⟨"INNER-VPN", rfl, { pfsKeyGroups := #["GROUP14"], proposals := #["AES256-SHA256"] },
      by simp [innerGateway, gateway, innerProfile, NameMap.find?], by simp [plan],
      ⟨"AES256-SHA256", by simp, by simp [innerGateway, gateway, innerProfile, NameMap.find?, plan]⟩, ?_⟩⟩
  · simp only [innerGateway, gateway, List.map_map, List.mem_toArray, List.mem_map]
    exact ⟨b.site, ht, rfl⟩
  · simp [IpsecPeerConfig.policyToward?, tunnel, plan, hlevel]
  · simp [innerGateway, gateway, NameMap.find?, plan]
  · intro n hn q hq
    simp only [List.mem_toArray, List.mem_singleton] at hn
    subst hn
    simp [innerGateway, gateway, innerProfile, NameMap.find?] at hq
    subst hq
    simp [IpsecPhase2Proposal.encrypts]

theorem all (S L : Nat) : ∀ a ∈ innerNetworks S L, ∀ b ∈ innerNetworks S L, a.site ≠ b.site → a.level = b.level →
    TunnelSetup (configs S L) a.gateway b.gateway := by
  refine tunnelSetup_of_follows plan (fun a ha b hb hs hl => ?_) fun a ha => ?_
  · obtain ⟨_, _, h1⟩ := mem_inner ha
    obtain ⟨_, _, h2⟩ := mem_inner hb
    refine ⟨fun h => hs (innerName_inj (l := a.level) ?_), ?_⟩
    · rw [h1, h2, ← hl] at h; exact h
    · simp [plan, hl, Nat.min_comm, Nat.max_comm]
  · obtain ⟨h1, h2, _⟩ := mem_inner ha
    refine ⟨_, ?_, follows ha⟩
    simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
    exact ⟨a.site, h1, .inr ⟨a.level, h2, rfl⟩⟩

theorem same_level_tunnels (S L : Nat) (h : 2 ≤ S) : SameLevelTunnels (configs S L) (innerNetworks S L) := by
  refine LevelsShared.sameLevelTunnels (fun a ha => ?_) (all S L)
  obtain ⟨h1, h2, _⟩ := mem_inner ha
  have mem (t : Nat) (ht : t ∈ numbers S) : (⟨innerName t a.level, t, a.level⟩ : InnerNetwork Nat Nat) ∈ innerNetworks S L := by
    simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, a.level, h2, rfl⟩
  by_cases hs : a.site = 1
  · exact ⟨_, mem 2 (by simp [numbers]; omega), by simp [hs], rfl⟩
  · exact ⟨_, mem 1 (by simp [numbers]; omega), by simpa using Ne.symm hs, rfl⟩

end Company.Reference
