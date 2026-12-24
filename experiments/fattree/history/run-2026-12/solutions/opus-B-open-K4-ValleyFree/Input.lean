import LeanBatfishLib

/-!
# Announcements a router rejects can be left out of its input

If every announcement of an input that is not kept by `p` has a next hop and is rejected by
the import policy of the session it comes over, a router's update is the same with or without
those announcements.
-/

namespace FatTree.Open.K4.InputFilter

open LeanBatfish LeanBatfish.Model

theorem collect_filter {α β : Type} (l : List α) (g : α → EvalM (Array β)) (p : α → Bool)
    (h : ∀ a ∈ l, p a = false → g a = .ok #[]) :
    Router.collect l g = Router.collect (l.filter p) g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hp : p a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), ← ih']
      have hg := h a List.mem_cons_self hp
      simp only [Router.collect, hg, bind, Except.bind, pure, Except.pure]
      split <;> simp_all
    | true =>
      rw [List.filter_cons_of_pos hp]
      simp only [Router.collect, ih']

/-- What a router takes of one external announcement. -/
def external (r : Router) : Ip × Route → EvalM (Array Route) := fun (ip, x) =>
  match r.externalPeers.find? (·.1 == ip) with
  | none => pure #[]
  | some (_, s) => return (← Bgp.importRoute r.config s x).toArray

theorem bgpStep_filter (net : Array Router) (r : Router) (X : Nat → RouterState) (old : RouterState)
    (oldMain : Rib) (input : Input) (p : Ip × Route → Bool)
    (h : ∀ a ∈ input.toList, p a = false → external r a = .ok #[]) :
    r.bgpStep net X old oldMain input = r.bgpStep net X old oldMain (input.filter p) := by
  unfold Router.bgpStep
  split
  · dsimp (config := {zeta := true}) only
    rw [collect_filter input.toList _ p ?side, Array.toList_filter]
    case side =>
      intro a ha hpa
      have := h a ha hpa
      obtain ⟨ip, x⟩ := a
      exact this
  · rfl
theorem step_filter (net : Array Router) (r : Router) (X : Nat → RouterState) (input : Input)
    (p : Ip × Route → Bool)
    (h : ∀ a ∈ input.toList, p a = false → external r a = .ok #[]) :
    r.update net X input = r.update net X (input.filter p) := by
  unfold Router.update Router.step
  simp only [bgpStep_filter net r X _ _ input p h]

end FatTree.Open.K4.InputFilter
