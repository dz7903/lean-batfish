import LeanBatfishLib.Smt.Transfer
import LeanBatfishLib.Smt.EvalExtra

/-!
# Verification conditions of other route transformations

`link_vc` proves a triple about `transfer`, a route's export by one router and import by
another. `route_vc [defs]` does the same for any transformation of a route built from the
functions `defs` unfolds (`transfer` by default), on literal configurations: redistribution
into BGP (`Bgp.redistribute`), or the export of a main-RIB route (`transferMain`). It handles
more of what configurations do than `link_vc`:

* closed matches of literal prefix spaces (the policies of `network` statements) and
  renderings of literal AS paths are evaluated (`reduceClosedExtra`);
* `set as-path prepend` with a literal list becomes one prepended AS at a time
  (`map_literal`, `prepend_literal`, and `map_pure` to run the list's evaluation), so that the
  policy's state stays a literal for `vcgen` and the AS path a form `AsPath.render_prepend`
  rewrites;
* the hypotheses on communities rewrite the program before `vcgen`, so that pre-export's
  guards fold away when the route's interface decides them (otherwise the exported route stays
  a variable whose substitution, after `vcgen`, is slow).
-/

namespace LeanBatfish.Smt

open LeanBatfish

/-- What router `u`, with configuration `cu`, sends of main-RIB route `r` (exported directly,
`Bgp.exportMainRibRoute`) to router `v`, with configuration `cv`, over session `s` seen from
`v`, after `v`'s import. -/
def transferMain (cu cv : Configuration) (s : Bgp.Session) (r : Route) : EvalM (Option Route) := do
  match ← Bgp.exportMainRibRoute cu s.reverse r with
  | none => pure none
  | some e => Bgp.importRoute cv s e

/-- A literal list of ASes prepended to a path (`set as-path prepend`), one AS at a time, the
form of `AsPath.render_prepend` and `AsPath.containsAs_prepend`. -/
theorem prepend_literal {α : Type} (x y : α) (ys : List α) (p : Array α) :
    (⟨x :: y :: ys⟩ : Array α) ++ p = #[x] ++ ((⟨y :: ys⟩ : Array α) ++ p) := by
  apply Array.toList_inj.mp; simp

/-- Mapping over a literal array maps over its list. -/
theorem map_literal {α β : Type} (f : α → β) (l : List α) :
    Array.map f ⟨l⟩ = ⟨l.map f⟩ := by
  simp

/-- The empty AS path renders as the empty string. -/
theorem AsPath.render_nil : AsPath.render ⟨[]⟩ = "" := rfl

syntax "route_vc_prepare" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "route_vc" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| route_vc_prepare []) => `(tactic| route_vc_prepare [LeanBatfish.Smt.transfer])
  | `(tactic| route_vc_prepare [$ls,*]) => `(tactic| (
    simp only [$ls,*, LeanBatfish.Smt.transfer, LeanBatfish.Smt.transferMain, Option.get!_some,
      LeanBatfish.Smt.AsPath.render_nil, map_pure, LeanBatfish.Smt.map_literal, List.map_cons, List.map_nil,
      LeanBatfish.Smt.prepend_literal, transfer_simp, policy_unfold, ↓reduceIte,
      LeanBatfish.Smt.reduceClosed, LeanBatfish.Smt.reduceClosedExtra]
    -- What the hypotheses fix about communities decides pre-export's guards, before `vcgen`
    -- names the exported route.
    try simp_bool_hyps
    try simp only [map_pure, transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra]
    resolve_regexes
    try simp only [map_pure, transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra]
    vcgen
    all_goals try simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq,
      false_implies] at *
    all_goals split_ands_at_hyps
    all_goals try subst_vars
    all_goals try simp only [transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra, LeanBatfish.Smt.AsPath.render_nil, LeanBatfish.Smt.map_literal, List.map_cons,
      List.map_nil, LeanBatfish.Smt.prepend_literal, Option.map_none, Option.getD_none,
      Option.some.injEq, exists_eq_left', reduceCtorEq, exists_false, true_and, and_true,
      and_false, false_and, and_imp, forall_eq', forall_eq, imp_false, not_true_eq_false,
      not_false_eq_true] at *
    all_goals try subst_vars
    all_goals simp_bool_hyps))

macro_rules
  | `(tactic| route_vc []) => `(tactic| route_vc [LeanBatfish.Smt.transfer])
  | `(tactic| route_vc [$ls,*]) => `(tactic| (
    route_vc_prepare [$ls,*]
    all_goals add_path_facts
    all_goals path_lengths
    all_goals solve_vc))

end LeanBatfish.Smt
