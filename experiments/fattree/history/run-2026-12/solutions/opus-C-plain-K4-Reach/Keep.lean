import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links, by the solver

Every link keeps the interfaces (labels `(0, w, v)` and, for main-RIB routes of `edge0_0`,
`(2, w, v)`), and every link along a shortest path delivers a shortest path (`(1, w, v)`).
`HasOrigin` stays folded for the solver; its lemmas rewrite the loop check of `edge0_0` and the
prepending of an AS.
-/

namespace FatTree.Plain.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
link_classes linkVc : table unfolding [linkPre, linkPost, linkErr, keepPost, deliverPost, Intf, Sel,
  IsOrigin, Origin, OwnBgp, Learned, Short, From, dist, reOf, false_or, or_false,
  HasOrigin.containsAs, HasOrigin.prepend, HasOrigin.origin]

end FatTree.Plain.K4.Sol
