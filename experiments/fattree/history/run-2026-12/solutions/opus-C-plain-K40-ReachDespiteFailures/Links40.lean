import experiments.fattree.runs.trial.Iface
import experiments.fattree.spec.plain.k40.Model

/-!
# The verification conditions of the links of the 40-pod fat tree (policy `plain`)

All BGP links of `FatTree.Plain.K40.network`, proved by the SMT solver from one condition per
class of links (`link_classes`):

* `keepVc`: every link keeps the receiver's interface (also for main-RIB routes from the
  origin), and a link one step away from the origin delivers a shortest route of the receiver
  when it delivers one (z3);
* `throughVc`: over a link one step away from the origin, a shortest route of the sender gets
  through (cvc5, which decides the loop check on the rendering that z3 does not).
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTree.PlainProof

def TK := table network snapshot notThrough
def TD := table network snapshot throughOnly

set_option maxRecDepth 100000 in
link_classes keepVc : TK unfolding [table, Pre, Post, Err, Iface, Short, AttrOk, OriginOk,
  Role.dist, Role.shape]

set_option maxRecDepth 100000 in
set_option crush.timeout 60 in
set_option crush.backend "cvc5" in
link_classes throughVc : TD unfolding [table, Pre, Post, Err, Iface, Short, AttrOk, OriginOk,
  Role.dist, Role.shape]

end FatTree.Plain.K40
