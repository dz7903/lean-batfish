import experiments.fattree.runs.trial.Links

/-!
# The verification conditions of the links, by the solver

`link_classes` proves the conditions of every link of `invTable` and `delTable`, one solver
run per class of links.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 0 in
link_classes inv_ok : invTable unfolding [recvOk0, recvOk1, recvOk2, recvOk3, recvOk4, recvOk5,
  preOf0, preOf10, preOf1, preOf2, preOf3, preOf4, preOf5,
  iface0, iface1, iface2, iface3, iface4, iface5, ifX_def, noStop_def]

set_option smt.classes.checked true in
set_option maxHeartbeats 0 in
link_classes del_ok : delTable unfolding [containsAs_nil, render_nil', len_single, len_single', delPre_def, delPost_def, short_def,
  shapeOk0, shapeOk1, shapeOk2, shapeOk3, shapeOk4, shapeOk5, shapeOk10,
  dist0, dist1, dist2, dist3, dist4, dist5, dist10,
  preOf0, preOf10, preOf1, preOf2, preOf3, preOf4, preOf5,
  iface0, iface1, iface2, iface3, iface4, iface5, ifX_def, noStop_def]

end FatTree.Plain.K40.Sol
