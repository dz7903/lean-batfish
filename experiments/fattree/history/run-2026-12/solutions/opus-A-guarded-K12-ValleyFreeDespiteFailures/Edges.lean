import experiments.fattree.runs.trial.Live

/-! Every edge router selects a route for the destination from some time on: one of its six
families of paths from `edge0_0` survives the failures. -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Trial

section
variable (F : List (Fin network.size × Fin network.size))
  (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (hlen : F.length ≤ 5) (ψ : Schedule network.size)
  (hψ : ψ.FairExcept (FatTree.bothWays network F)) (env : network.system.Env)
  (henv : ∀ t i, FatTree.Quiet network i (env t i))

/-- The hop from `k` to `r` is down. -/
def Failed (k r : Nat) : Prop := ∃ x ∈ FatTree.bothWays network F, x.1.val = k ∧ x.2.val = r

def R' (a : Nat) : Prop := ∃ h : a < network.size, R ψ env ⟨a, h⟩

theorem goodHop_spec {k r : Nat} (h : goodHop k r = true) :
    ∃ hr : r < network.size, ∃ l ∈ (network.routers[r]'(by exact hr)).bgpLinks, l.sender = k ∧
      goodLinkIn network.routers (network.routers[r]'(by exact hr)) l = true := by
  unfold goodHop at h
  split at h
  · rename_i rr hrr
    obtain ⟨hr, hrr⟩ := Array.getElem?_eq_some_iff.mp hrr
    subst hrr
    obtain ⟨l, hl, hg⟩ := Array.any_eq_true'.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact ⟨hr, l, hl, hg.1, hg.2⟩
  · cases h

include hF hψ henv in
theorem chain_live : ∀ (alt : List (Nat × Nat)) (a b : Nat), chainB a alt b = true →
    R' ψ env a → (∀ h ∈ alt, goodHop h.1 h.2 = true) → (∀ h ∈ alt, ¬ Failed F h.1 h.2) →
    R' ψ env b
  | [], a, b, hch, ha, _, _ => by
    simp only [chainB, beq_iff_eq] at hch
    subst hch; exact ha
  | h :: hs, a, b, hch, ha, hg, hf => by
    simp only [chainB, Bool.and_eq_true, beq_iff_eq] at hch
    obtain ⟨h1, h2⟩ := hch
    refine chain_live hs h.2 b h2 ?_ (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    obtain ⟨hr, l, hl, hs', hgl⟩ := goodHop_spec (hg h List.mem_cons_self)
    obtain ⟨hka, hR⟩ := ha
    have hnf : ((⟨a, hka⟩ : Fin network.size), (⟨h.2, hr⟩ : Fin network.size)) ∉
        FatTree.bothWays network F :=
      fun hm => hf h List.mem_cons_self ⟨_, hm, h1.symm, rfl⟩
    exact ⟨hr, hop_live allChecks_ok F hF ψ hψ env henv hR hl (hs'.trans h1) hgl hnf⟩

include hF hlen hψ henv in
theorem edge_live (e : Fin network.size) (he : isEdgeB e = true) : R ψ env e := by
  have hc := allChecks_ok
  obtain ⟨-, -, -, hedges, -, -, hE⟩ := checks_parts hc
  by_cases heE : e.val = E
  · exact e_live hc F hF ψ hψ env henv e heE
  have hck : edgeCheck e.val = true := by
    unfold edgesCheck at hedges
    have := List.all_eq_true.mp hedges e (List.mem_finRange e)
    simp only [he, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, heE,
      false_or] at this
    exact this
  unfold edgeCheck at hck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hck
  obtain ⟨-, hfam⟩ := hck
  by_cases hex : ∃ j, j < 6 ∧ ∃ alt ∈ (families e.val).getD j [], ∀ h ∈ alt, ¬ Failed F h.1 h.2
  · obtain ⟨j, hj, alt, halt, hok⟩ := hex
    obtain ⟨-, hall⟩ := hfam j hj
    obtain ⟨hch, hgood⟩ := hall alt halt
    have hR := chain_live F hF ψ hψ env henv alt E e.val hch
      ⟨hE, e_live hc F hF ψ hψ env henv ⟨E, hE⟩ rfl⟩
      (fun h hh => ((hgood h hh).1).1) hok
    obtain ⟨hlt, hR⟩ := hR
    rwa [show (⟨e.val, hlt⟩ : Fin network.size) = e from Fin.ext rfl] at hR
  · exfalso
    have hcover : ∀ j, j < 6 → j ∈ F.filterMap fun x => optOf (families e.val) x.1.val x.2.val := by
      intro j hj
      obtain ⟨hne, hall⟩ := hfam j hj
      obtain ⟨alt, halt⟩ := List.exists_mem_of_ne_nil _ hne
      have : ∃ h ∈ alt, Failed F h.1 h.2 := by
        apply Classical.byContradiction
        intro hno
        exact hex ⟨j, hj, alt, halt, fun h hh hfl => hno ⟨h, hh, hfl⟩⟩
      obtain ⟨h, hh, x, hx, hx1, hx2⟩ := this
      obtain ⟨⟨_, h1⟩, h2⟩ := (hall alt halt).2 h hh
      obtain ⟨y, hy, hxy⟩ := mem_bothWays F hx
      refine List.mem_filterMap.mpr ⟨y, hy, ?_⟩
      rcases hxy with rfl | rfl
      · rw [hx1, hx2]; exact h1
      · simp only at hx1 hx2
        rw [hx1, hx2]; exact h2
    have := length_ge_of_range 6 _ hcover
    have := List.length_filterMap_le (fun x : Fin network.size × Fin network.size =>
      optOf (families e.val) x.1.val x.2.val) F
    omega

end

end FatTree.Guarded.K12.Trial
