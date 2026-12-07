import LeanBatfish
import Std.WP

/-!
# Specifications for the policy interpreter's leaves

`vcgen` walks the policy monad. Below it, policies compute values in `EvalM` (matching a
prefix list, an AS-path list, a community expression) with loops over their arguments. These
specifications stop `vcgen` there: the computation stays in the verification condition as a
value, `wp x post epost`, for `simp` and the solver to evaluate once its arguments are known.
-/

namespace LeanBatfish.Policy

open Std.WP Lean.Order

/-- A computation in `EvalM` as an opaque value. -/
theorem Triple.leaf {α : Type} (x : EvalM α) {post : α → Prop} {epost : String → Prop} :
    Triple x (wp x post epost) post epost := ⟨PartialOrder.rel_refl⟩

@[spec] theorem permits_spec (l : AsPathAccessList) (p : AsPath) {post epost} :
    Triple (l.permits p) (wp (l.permits p) post epost) post epost := Triple.leaf _

@[spec] theorem regexFind_spec (r s : String) {post epost} :
    Triple (regexFind r s) (wp (regexFind r s) post epost) post epost := Triple.leaf _

@[spec] theorem communitySetExpr_spec (e : CommunitySetExpr) (ctx : CommunityContext) (fuel : Nat)
    {post epost} :
    Triple (e.eval ctx fuel) (wp (e.eval ctx fuel) post epost) post epost := Triple.leaf _

@[spec] theorem communitySetMatchExpr_spec (e : CommunitySetMatchExpr) (ctx : CommunityContext)
    (fuel : Nat) (cs : CommunitySet) {post epost} :
    Triple (e.eval ctx fuel cs) (wp (e.eval ctx fuel cs) post epost) post epost := Triple.leaf _

@[spec] theorem asPathExpr_spec (c : Configuration) (p : AsPath) (fuel : Nat) (e : AsPathExpr)
    {post epost} :
    Triple (e.eval c p fuel) (wp (e.eval c p fuel) post epost) post epost := Triple.leaf _

@[spec] theorem asPathMatchExpr_spec (c : Configuration) (fuel : Nat) (e : AsPathMatchExpr)
    (p : AsPath) {post epost} :
    Triple (e.eval c fuel p) (wp (e.eval c fuel p) post epost) post epost := Triple.leaf _

end LeanBatfish.Policy
