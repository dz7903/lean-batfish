import experiments.fattree.runs.trial.Run
import experiments.fattree.spec.Spec

/-!
# Paths along working links, and the pigeonhole principle for failed links
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem nodup_len_le : ∀ (G S : List Nat), S.Nodup → (∀ x ∈ S, x ∈ G) → S.length ≤ G.length := by
  intro G
  induction G with
  | nil => intro S _ h; cases S with
    | nil => simp
    | cons x _ => exact absurd (h x (by simp)) (by simp)
  | cons a G ih =>
    intro S hS h
    have h1 := ih (S.erase a) (hS.erase a) (fun x hx => by
      have hxa : x ≠ a := by
        intro hxa; subst hxa; exact (List.Nodup.not_mem_erase hS) hx
      have := h x (List.mem_of_mem_erase hx)
      simp at this; rcases this with h | h; exact absurd h hxa; exact h)
    by_cases ha : a ∈ S
    · rw [List.length_erase_of_mem ha] at h1; simp; omega
    · rw [List.erase_of_not_mem ha] at h1; simp; omega

theorem pigeon6 (G : List Nat) (hG : G.length ≤ 5) : ∃ g, g < 6 ∧ g ∉ G := by
  apply Classical.byContradiction
  intro h
  have hsub : ∀ x ∈ List.range 6, x ∈ G := by
    intro g hg
    have hg' : g < 6 := List.mem_range.mp hg
    apply Classical.byContradiction
    intro hn
    exact h ⟨g, hg', hn⟩
  have := nodup_len_le G (List.range 6) List.nodup_range hsub
  simp at this
  omega

section
variable (N : Network) (e0 : Nat) (D : Nat → Nat)

/-- Router `b` reads router `a` over a link and is one farther. -/
def stepOK (a b : Nat) : Bool :=
  b != e0 && decide (a < N.size) && decide (b < N.size) &&
    (N.routers[b]!.bgpLinks.any (·.sender == a)) && D b == D a + 1

/-- The routers of `L`, in order, each one step from the previous one. -/
def chainFrom (prev : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => stepOK N e0 D prev b && chainFrom b rest

/-- No link of the path from `prev` along `L` is in `F`. -/
def NoFail (F : List (Fin N.size × Fin N.size)) (prev : Nat) : List Nat → Prop
  | [] => True
  | b :: rest => (∀ p ∈ F, ¬ (p.1.val = prev ∧ p.2.val = b)) ∧ NoFail F b rest

theorem reach_chain (F : List (Fin N.size × Fin N.size)) :
    ∀ (L : List Nat) (prev : Fin N.size), Reach N e0 D F prev → chainFrom N e0 D prev.val L = true →
      NoFail N F prev.val L → ∀ m, (prev.val :: L).getLast? = some m → ∃ hm : m < N.size,
        Reach N e0 D F ⟨m, hm⟩ := by
  intro L
  induction L with
  | nil =>
    intro prev hr _ _ m hm
    simp at hm; subst hm; exact ⟨prev.isLt, hr⟩
  | cons b rest ih =>
    intro prev hr hc hnf m hm
    simp only [chainFrom, Bool.and_eq_true] at hc
    obtain ⟨hs, hc⟩ := hc
    simp only [stepOK, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq,
      Array.any_eq_true'] at hs
    obtain ⟨⟨⟨⟨hne, _⟩, hb⟩, hl⟩, hD⟩ := hs
    have hrb : Reach N e0 D F ⟨b, hb⟩ := by
      refine Reach.step prev ⟨b, hb⟩ hr ?_ hne ?_ hD
      · intro hmem
        exact hnf.1 _ hmem ⟨rfl, rfl⟩
      · have : N.routers[b]! = N.routers[(⟨b, hb⟩ : Fin N.size)] := by
          simp [getElem!_pos, hb]
        rw [this] at hl
        obtain ⟨l, hl, hls⟩ := hl
        exact ⟨l, hl, by simpa using hls⟩
    refine ih ⟨b, hb⟩ hrb hc hnf.2 m ?_
    simpa [List.getLast?_cons] using hm

/-- Each link of the path from `prev` along `L` is in group `g`, in both directions. -/
def inGroup (grp : Nat → Nat → Option Nat) (g : Nat) (prev : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => grp prev b == some g && grp b prev == some g && inGroup grp g b rest

theorem noFail_of_group (grp : Nat → Nat → Option Nat) (g : Nat)
    (F : List (Fin N.size × Fin N.size))
    (hg : g ∉ F.filterMap fun p => grp p.1.val p.2.val) :
    ∀ (L : List Nat) (prev : Nat), inGroup grp g prev L = true →
      NoFail N (FatTree.bothWays N F) prev L := by
  intro L
  induction L with
  | nil => intro _ _; trivial
  | cons b rest ih =>
    intro prev h
    simp only [inGroup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, ih b h3⟩
    intro p hp ⟨hp1, hp2⟩
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨⟨u, v⟩, huv, hp⟩ := hp
    apply hg
    rcases hp with rfl | rfl
    · exact List.mem_filterMap.mpr ⟨(u, v), huv, by simp only at hp1 hp2; rw [hp1, hp2]; exact h1⟩
    · exact List.mem_filterMap.mpr ⟨(u, v), huv, by simp only at hp1 hp2; rw [hp1, hp2]; exact h2⟩

end

end FatTreeTrial
