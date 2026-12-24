import LeanBatfishLib

/-!
# Inputs a router ignores

An update gives the same state when the input loses announcements that every session with a
peer outside the network rejects.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

theorem collect_filter {α β : Type} (xs : List α) (f : α → EvalM (Array β)) (q : α → Bool)
    (h : ∀ a ∈ xs, q a = false → f a = pure #[]) :
    Router.collect xs f = Router.collect (xs.filter q) f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hq : q a
    · rw [List.filter_cons_of_neg (by simp [hq]), ← ih]
      simp only [Router.collect, h a (by simp) hq]
      simp [bind, Except.bind, pure, Except.pure]
      split <;> simp_all
    · rw [List.filter_cons_of_pos hq]
      simp only [Router.collect, ih]

theorem bgpStep_filter (net : Array Router) (r : Router) (X : Nat → RouterState)
    (old : RouterState) (oldMain : Rib) (input : Input) (q : Ip × Route → Bool)
    (h : ∀ a ∈ input, q a = false → ∀ e ∈ r.externalPeers,
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.bgpStep net X old oldMain input = r.bgpStep net X old oldMain (input.filter q) := by
  unfold Router.bgpStep
  simp only [Array.toList_filter]
  rw [← collect_filter input.toList _ q]
  intro a ha hq
  obtain ⟨ip, x⟩ := a
  simp only
  split
  · rfl
  · rename_i e he
    rw [h _ (Array.mem_toList_iff.mp ha) hq _ (Array.mem_of_find?_eq_some he)]
    rfl

theorem step_filter (net : Array Router) (r : Router) (X : Nat → RouterState)
    (input : Input) (q : Ip × Route → Bool)
    (h : ∀ a ∈ input, q a = false → ∀ e ∈ r.externalPeers,
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.step net X input = r.step net X (input.filter q) := by
  unfold Router.step
  simp only [bgpStep_filter net r X _ _ input q h]

end FatTree.Trial
