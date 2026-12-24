import LeanBatfishLib

/-!
# Inputs that an update ignores

A route from outside that every import drops leaves no trace in an update: the update with an
input is the update with the input without such routes.
-/

namespace FatTree.Open.K20.VF

open LeanBatfish LeanBatfish.Model

theorem collect_filter {α β : Type} (f : α → EvalM (Array β)) (keep : α → Bool) :
    ∀ (xs : List α), (∀ a ∈ xs, keep a = false → f a = .ok #[]) →
      Router.collect xs f = Router.collect (xs.filter keep) f
  | [], _ => rfl
  | a :: as, h => by
    have ih := collect_filter f keep as (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hk : keep a with
    | true =>
      simp only [Router.collect, List.filter_cons, hk, ite_true, ih]
    | false =>
      simp only [Router.collect, List.filter_cons, hk, Bool.false_eq_true, ite_false,
        h a (List.mem_cons_self ..) hk, ← ih, bind, Except.bind, pure, Except.pure]
      cases Router.collect as f <;> simp

/-- What `Router.bgpStep` does with one route from outside. -/
def extImport (r : Router) : Ip × Route → EvalM (Array Route) := fun (ip, x) =>
  match r.externalPeers.find? (·.1 == ip) with
  | none => pure #[]
  | some (_, s) => return (← Bgp.importRoute r.config s x).toArray

theorem bgpStep_filter (net : Array Router) (r : Router) (X : Nat → RouterState)
    (old : RouterState) (oldMain : Rib) (input : Input) (keep : Ip × Route → Bool)
    (h : ∀ a ∈ input, keep a = false → extImport r a = .ok #[]) :
    r.bgpStep net X old oldMain input = r.bgpStep net X old oldMain (input.filter keep) := by
  have key : ∀ F : Ip × Route → EvalM (Array Route),
      (∀ a ∈ input, keep a = false → F a = .ok #[]) →
      Router.collect input.toList F = Router.collect (input.filter keep).toList F := by
    intro F hF
    rw [Array.toList_filter]
    exact collect_filter F keep input.toList (fun a ha hk => hF a (Array.mem_toList_iff.mp ha) hk)
  unfold Router.bgpStep
  dsimp only
  rw [key]
  rintro ⟨ip, x⟩ ha hk
  exact h _ ha hk

theorem step_filter (net : Array Router) (r : Router) (X : Nat → RouterState) (input : Input)
    (keep : Ip × Route → Bool) (h : ∀ a ∈ input, keep a = false → extImport r a = .ok #[]) :
    r.step net X input = r.step net X (input.filter keep) := by
  unfold Router.step
  simp only [bgpStep_filter net r X _ _ input keep h]
