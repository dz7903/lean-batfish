import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Communities

/-!
# What the fabric's routing policies leave alone (statement)

The policies of the fabric only set local preferences, metrics and communities, and they only
add communities. So the route a policy writes keeps the AS path of the route it starts from,
its `generated` mark and its BGP attributes, and keeps the WAN's mark when both the original
route and the route it starts from carry it.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

mutual

/-- The statement writes neither the AS path nor the intermediate attributes, and sets
communities only to sets that include the route's own. -/
def stmtFrameOk : Statement → Bool
  | .setCommunities (.union es) => (es.any fun e => match e with | .input => true | _ => false) &&
    es.all (cleanElem Bgp.noExport) && es.all (cleanElem Bgp.noAdvertise)
  | .setCommunities _ => false
  | .prependAsPath _ | .excludeAsPath _ => false
  | .static .removePrivateAs | .static .setWriteIntermediateBgpAttributes
  | .static .setReadIntermediateBgpAttributes => false
  | .ifThen g ⟨ts⟩ ⟨fs⟩ => exprFrameOk g && stmtsFrameOk ts && stmtsFrameOk fs
  | .traceable ⟨inner⟩ => stmtsFrameOk inner
  | _ => true

def stmtsFrameOk : List Statement → Bool
  | [] => true
  | st :: sts => stmtFrameOk st && stmtsFrameOk sts

def exprFrameOk : BooleanExpr → Bool
  | .conjunction ⟨es⟩ | .disjunction ⟨es⟩ | .conjunctionChain ⟨es⟩ | .firstMatchChain ⟨es⟩ =>
    exprsFrameOk es
  | .not e => exprFrameOk e
  | .withEnvironment e ⟨pre⟩ ⟨post⟩ ⟨postTrue⟩ =>
    exprFrameOk e && stmtsFrameOk pre && stmtsFrameOk post && stmtsFrameOk postTrue
  | _ => true

def exprsFrameOk : List BooleanExpr → Bool
  | [] => true
  | e :: es => exprFrameOk e && exprsFrameOk es

end

/-- Every policy of the configuration passes `stmtFrameOk`, and it reads the original route. -/
def configFrameOk (c : Configuration) : Bool :=
  !useOutputAttributesFor c && c.routingPolicies.all fun (_, p) => p.statements.all stmtFrameOk

/-- The route carries the WAN's mark. -/
abbrev Tagged (r : Route) : Prop := (communitiesOf r).contains externalTag = true

theorem configFrameOk_all : network.routers.all (fun r => configFrameOk r.config) = true := by
  native_decide

end FatTree.Paths.K4.Trial
