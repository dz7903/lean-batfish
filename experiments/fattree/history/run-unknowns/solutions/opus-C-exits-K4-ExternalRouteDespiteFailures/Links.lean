import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of all the BGP links, by the SMT solver
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxRecDepth 100000
set_option smt.classes.ids false

link_classes linksVc : table unfolding [table, Pre, Post, Err, C, Base, NoAs, closed, edgeAses, lowAses, communitiesOf, tenantTag, downTag, externalTag, ↓reduceIte, Nat.reduceLT, Nat.reduceBEq, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, and_true, Option.getD_some, Option.getD_none, Option.map_some, Option.map_none, LeanBatfish.CommunitySet.contains_empty, UInt32.reduceOfNat]

end FatTree.Exits.K4.Sol
