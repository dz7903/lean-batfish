import LeanBatfishLib.Lemmas.Routing.BgpRoutes

/-!
# What a route becomes over a link

`transfer`: the sender's export of a route, then the receiver's import. The interfaces of a
symbolic proof are related by conditions on `transfer`, one per link.
-/

namespace LeanBatfish.Smt

open LeanBatfish

/-- What router `u`, with configuration `cu`, sends of route `r` to router `v`, with
configuration `cv`, over session `s` seen from `v`, after `v`'s import. -/
def transfer (cu cv : Configuration) (s : Bgp.Session) (r : Route) : EvalM (Option Route) := do
  match ← Bgp.exportRoute cu s.reverse r with
  | none => pure none
  | some e => Bgp.importRoute cv s e

end LeanBatfish.Smt
