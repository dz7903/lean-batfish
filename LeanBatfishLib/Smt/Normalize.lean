import LeanBatfishLib.Smt.Unfold
import LeanBatfishLib.Smt.Communities
import LeanBatfishLib.Smt.AsPaths

/-!
# Normal forms for the verification conditions of a link

`transfer_simp` rewrites what BGP and the policies do to a route into the terms the solver
reads: membership of literal communities (`CommunitySet.contains`), the rendering of the AS
path (`AsPath.render`, prepended to by literal ASes), and plain conditionals instead of the
`Option` guards of pre-export.
-/

namespace LeanBatfish.Smt

open LeanBatfish LeanBatfish.Policy

theorem ite_unit_bind {β : Type} (c : Prop) [Decidable c] (f : Unit → Option β) :
    (if c then some () else none).bind f = if c then f () else none := by
  split <;> rfl

theorem anyM_is (xs : Array Community) (d : Community) :
    xs.anyM (m := EvalM) (fun c => pure (c == d)) = pure (xs.contains d) := by
  rw [Array.anyM_pure]
  congr 1
  simp only [Array.contains, Array.any_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨i, h, e⟩ <;> exact ⟨i, h, by simp only [beq_iff_eq] at e ⊢; exact e.symm⟩

theorem toArray_contains (s : CommunitySet) (c : Community) : s.toArray.contains c = s.contains c :=
  rfl

theorem foldl_mk {α β : Type} (f : β → α → β) (init : β) (l : List α) :
    Array.foldl f init ⟨l⟩ = l.foldl f init := by
  simp [← Array.foldl_toList]

attribute [transfer_simp high] AsPath.render_prepend_prepend

attribute [transfer_simp] foldl_mk List.foldl_toArray' Option.pure_def Option.bind_eq_bind ite_unit_bind Option.bind_some Option.bind_none anyM_is toArray_contains
  CommunitySet.contains_ofArray CommunitySet.contains_union CommunitySet.contains_filter
  CommunitySet.contains_empty CommunitySet.contains_mk_empty Array.contains_append
  AsPath.render_prepend AsPath.containsAs_prepend AsPath.length_prepend AsPath.length_nil
  BgpAttrs.defaultLocalPreference
  CommunitySetExpr.eval.eq_2 CommunitySetExpr.eval.eq_3 CommunitySetExpr.eval.eq_4
  CommunitySetMatchExpr.eval.eq_2 CommunitySetMatchExpr.eval.eq_8 CommunityMatchExpr.eval.eq_2
  Array.mapM_eq_mapM_toList List.mapM_cons List.mapM_nil List.foldl_cons
  List.foldl_nil Array.empty_append Bgp.preExport Bgp.preExport.reflectedClusterList
  Bgp.postExport Bgp.policyContext Bgp.allowAsPathOut Bgp.dropNonTransitive Bgp.exportRoute
  Bgp.importRoute Route.modifyBgp Route.communities Route.asPath Route.nextHopIp?
  Route.isBgpRoute AsPathAccessList.permits guard Option.map_some Option.getD_some
  Bool.and_true Bool.true_and Bool.and_false Bool.false_and Bool.not_eq_true'
  Bool.or_self Bool.and_self decide_eq_true_eq

end LeanBatfish.Smt
