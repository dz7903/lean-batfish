import experiments.fattree.runs.trial.Facts

/-! AS paths that are walks to the origin, and the shortest ones. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model

variable {N : Network} {d : Array Nat} {u : Array (List Nat)}

/-- `p` is the AS path of a walk from a neighbor of router `i` to the origin. -/
def G (N : Network) : Nat → List AsSet → Prop
  | i, [] => i = origin
  | i, s :: rest => ∃ l ∈ links N i, s = AsSet.single l.session.remoteAs ∧ G N l.sender rest

theorem linkOk {i : Nat} (h : allB N d u = true) (hi : i < 180) {l : BgpLink}
    (hl : l ∈ links N i) : LinkOk N d u i l :=
  linkOk_of ((allB_parts h).2.2.2.1 i hi |>.2.2.1 l hl)

theorem G_dist (h : allB N d u = true) : ∀ (p : List AsSet) (i : Nat), i < 180 → G N i p →
    d[i]! ≤ p.length := by
  intro p
  induction p with
  | nil => intro i _ hg; simp only [G] at hg; subst hg; simp [(allB_parts h).2.1]
  | cons s rest ih =>
    intro i hi hg
    obtain ⟨l, hl, _, hg⟩ := hg
    have hok := linkOk h hi hl
    have := ih l.sender hok.lt hg
    have := hok.tri
    simp only [List.length_cons]
    omega

theorem tierF_single (a : Nat) : tierF N (AsSet.single a) = tierOfAs N a := rfl

theorem G_tight (h : allB N d u = true) : ∀ (p : List AsSet) (i : Nat), i < 180 → G N i p →
    p.length = d[i]! → p.reverse.mapM (tierF N) = some u[i]! ∧
      ∀ s ∈ p, ∃ m, m < 180 ∧ s = AsSet.single (asnT N m) ∧ d[m]! < d[i]! := by
  intro p
  induction p with
  | nil =>
    intro i _ hg _
    simp only [G] at hg; subst hg
    simp [(allB_parts h).2.2.1]
  | cons s rest ih =>
    intro i hi hg hlen
    obtain ⟨l, hl, hs, hg⟩ := hg
    have hok := linkOk h hi hl
    have h1 := G_dist h rest l.sender hok.lt hg
    have h2 := hok.tri
    simp only [List.length_cons] at hlen
    have hj : rest.length = d[l.sender]! := by omega
    have hij : d[i]! = d[l.sender]! + 1 := by omega
    obtain ⟨ihm, ihs⟩ := ih l.sender hok.lt hg hj
    refine ⟨?_, ?_⟩
    · have ht := hok.tight hij
      simp only [List.reverse_cons, List.mapM_append, ihm, hs, tierF_single]
      cases hto : tierOfAs N l.session.remoteAs with
      | none => rw [hto] at ht; cases ht
      | some t =>
        rw [hto] at ht
        simp only [Option.map_some, Option.some.injEq] at ht
        simp only [List.mapM_cons, List.mapM_nil, tierF_single, hto]
        simp [ht]
    · intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact ⟨l.sender, hok.lt, by rw [hs, hok.ras], by omega⟩
      · obtain ⟨m, hm, hsm, hdm⟩ := ihs s' hs'
        exact ⟨m, hm, hsm, by omega⟩

theorem G_origin_mem (h : allB N d u = true) : ∀ (rest : List AsSet) (s : AsSet) (i : Nat),
    i < 180 → G N i (s :: rest) → AsSet.single originAs ∈ s :: rest := by
  intro rest
  induction rest with
  | nil =>
    intro s i hi hg
    obtain ⟨l, hl, hs, hg⟩ := hg
    simp only [G] at hg
    have hok := linkOk h hi hl
    simp [hs, hok.toOrigin hg]
  | cons s' rest ih =>
    intro s i hi hg
    obtain ⟨l, hl, _, hg⟩ := hg
    have hok := linkOk h hi hl
    exact List.mem_cons_of_mem _ (ih s' l.sender hok.lt hg)

theorem containsAs_single {p : AsPath} {a : Nat} (h : AsSet.single a ∈ p.toList) :
    Bgp.AsPath.containsAs p a = true := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_true']
  exact ⟨_, Array.mem_toList_iff.mp h, by simp [Bgp.AsSet.contains, AsSet.single]⟩

theorem containsAs_false {p : AsPath} {a : Nat}
    (h : ∀ s ∈ p.toList, ∃ b, s = AsSet.single b ∧ b ≠ a) :
    Bgp.AsPath.containsAs p a = false := by
  unfold Bgp.AsPath.containsAs
  rw [Bool.eq_false_iff]
  intro hc
  rw [Array.any_eq_true'] at hc
  obtain ⟨s, hs, hc⟩ := hc
  obtain ⟨b, rfl, hb⟩ := h s (Array.mem_toList_iff.mpr hs)
  simp [Bgp.AsSet.contains, AsSet.single] at hc
  exact hb hc.symm

end FatTree.Plain.K12.Trial
