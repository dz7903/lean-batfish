import experiments.fattree.runs.trial.ListSound
import experiments.fattree.runs.trial.ListCheck
import experiments.fattree.runs.trial.RflFacts

/-!
# The exact environments are true
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model Company Company.Rx Company.Abs

theorem keyOk_of (l : AsPathAccessList) (h : knownKeys.contains (keyOf l) = true) : keyOk (keyOf l) = true := by
  have := keys_ok
  simp only [List.all_eq_true] at this
  exact this _ (List.contains_iff_mem.mp h)

/-- The common core: from a passing list check, the list's value on `N ++ W`. -/
theorem list_value (t : Nat) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (wan : Bool) (nets : List Nat)
    (l : AsPathAccessList) (hk : keyOk (keyOf l) = true)
    (hchk : check (listRs (keyOf l)) [] nets (listP (keyOf l) wan) = true)
    (Ns : List Nat) (hNs : ∀ a ∈ Ns, a ∈ nets) (hNs' : ∀ a ∈ Ns, a ∈ netAsns) (asns : List Nat)
    (hasns : ∀ b ∈ asns, 0 < b ∧ b < 4200000000)
    (hW : ∀ u, 1 ≤ u → u ≤ 4 →
      (regexFind (classRegex u) (AsPath.render (((64500 :: asns).map AsSet.single).toArray)) = .ok true ↔ u = t))
    (b : Bool) (hb : predKey (predOf wan t) (keyOf l) = some b) :
    l.permits (((Ns ++ 64500 :: asns).map AsSet.single).toArray) = .ok b := by
  simp only [keyOk, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨⟨hre, hcl⟩, _⟩, _⟩ := hk
  have hcb : ∀ r ∈ listRs (keyOf l), CB r = true := by
    intro r hr
    simp only [listRs, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩
    · exact (hre x hx).2
    · exact (hcl c hc).2
  have hP := check_sound _ [] nets _ hchk Ns hNs asns hasns
  rw [finals_eq _ hcb _ (by simp)] at hP
  generalize hS : AsPath.render (((Ns ++ 64500 :: asns).map AsSet.single).toArray) = S at hP
  generalize hSW : AsPath.render (((64500 :: asns).map AsSet.single).toArray) = SW at hW
  simp only [listP, listRs, List.map_append, List.map_map] at hP
  rw [List.take_left' (by simp), List.drop_left' (by simp)] at hP
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hP
  have hPt := hP t (by omega)
  rcases hPt with hne | hm
  · exfalso; apply hne
    apply List.map_congr_left
    intro c hc
    have hc14 : c ∈ [1, 2, 3, 4] := (List.mem_filter.mp hc).1
    have hcl' := hcl c hc
    have hin : classRegex c ∈ classRes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc14
      rcases hc14 with rfl | rfl | rfl | rfl <;> simp [classRes]
    have h1 := class_inv' Ns hNs' asns hasns _ hin
    rw [hS, hSW, regexFind_pr _ _ hcl'.1, regexFind_pr _ _ hcl'.1] at h1
    simp only [Except.ok.injEq] at h1
    simp only [Function.comp]
    rw [h1]
    have h2 := hW c (by simp at hc14; omega) (by simp at hc14; omega)
    rw [regexFind_pr _ _ hcl'.1] at h2
    cases hf : (pr (classRegex c)).find SW
    · have : c ≠ t := by rw [hf] at h2; simpa using h2
      simp [this]
    · rw [hf] at h2
      have : c = t := h2.mp rfl
      simp [this]
  · rw [hb] at hm
    simp only [beq_iff_eq] at hm
    apply permits_eq l _ (fun x hx => (hre (x.action == .permit, x.regex)
      (by simp only [keyOf, List.mem_map]; exact ⟨x, hx, rfl⟩)).1) b
    rw [← hm]
    apply predKey_congr
    intro x hx
    have this0 := lookupV_eq (keyOf l) (fun ρ => (pr ρ).find S) x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have e : List.map ((fun r => r.find S) ∘ fun x => pr x.snd) (keyOf l) =
        List.map (fun x => (pr x.snd).find S) (keyOf l) := rfl
    rw [e, this0, hS]

theorem env_ok' {p : Prefix} {d t s : Nat} (hd : InDest d p) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    EnvOk p t s (aslExp t) (rfExp d) := by
  refine ⟨?_, ?_⟩
  · intro r hr l b hl
    unfold aslExp at hl
    split at hl
    · rename_i hk
      have hko := keyOk_of l hk
      have hko' := hko
      simp only [keyOk, Bool.and_eq_true] at hko'
      obtain ⟨⟨_, hchk⟩, _⟩ := hko'
      obtain ⟨_, _, _, _, _, ⟨Ns, asns, hNs, hW, hpath⟩, _⟩ := hr
      rw [hpath]
      have e : predOf false t = fun ρ => if isInternalRe ρ then none else some (predRe ρ t) := by
        funext ρ; simp [predOf]
      exact list_value t ht1 ht4 false netAsns l hko hchk Ns hNs hNs asns hW.1 hW.2 b (by rw [e]; exact hl)
    · cases hl
  · intro r hrp l b hl
    rw [hrp]; exact rfl_sound hd l b hl

theorem wan_env_ok' {p : Prefix} {d t : Nat} (hd : InDest d p) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    WanEnvOk p t (aslW t) (rfExp d) := by
  refine ⟨?_, ?_⟩
  · intro asns hasns hcls l b hl
    unfold aslW at hl
    split at hl
    · rename_i hk
      have hko := keyOk_of l hk
      have hko' := hko
      simp only [keyOk, Bool.and_eq_true] at hko'
      obtain ⟨_, hchk⟩ := hko'
      have e : predOf true t = fun ρ => if isInternalRe ρ then some false else some (predRe ρ t) := by
        funext ρ; simp [predOf]
      have := list_value t ht1 ht4 true _ l hko hchk [] (by simp) (by simp) asns hasns hcls b
        (by rw [e]; exact hl)
      simpa using this
    · cases hl
  · intro q hq l b hl
    rw [hq]; exact rfl_sound hd l b hl

end Company.Policies.K4
