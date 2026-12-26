import experiments.fattree.runs.trial.Defs
import experiments.fattree.spec.tenants.k4.Model
namespace FatTree.Sol.K4
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged
def table0 := tableOf [1, 2, 3, 4, 5, 6, 7, 8] FatTree.Tenants.K4.network
def sel (l : LinkSpec Lbl) : Bool := match l.label with | .dCA _ _ => true | _ => false
def table : LinkTable Lbl := { table0 with links := (table0.links.filter sel).take 8 }

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
set_option crush.timeout 120 in
link_classes linksOk : table unfolding [table0, tableOf, Pre, Post, Err, RoleOE, RoleXE, RoleA, RoleC, OrigE, FromIp, Plain, NoneOf, PathIn, PathAny, podsExcept, idxExcept, allPods, reEdgePod, reEdgeIdx, reAEPod, reIdx, reCAEPod, has, ten, DOWN, Option.getD_some, Option.getD_none, containsAs_nil, Option.isSome_none, Option.isSome_some]
