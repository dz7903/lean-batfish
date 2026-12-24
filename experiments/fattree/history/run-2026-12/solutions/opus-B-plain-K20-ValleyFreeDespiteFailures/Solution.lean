import experiments.fattree.runs.trial.Main
import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# VF for the fat tree with 20 pods under the policy `plain`

The CB-graph of `FatTreeVF.graph`, instantiated on the network: the checks it needs
(`FatTreeVF.checkB`) and the link-disjoint chains of each edge router (`chainsOk`) are
computed. The conclusion comes from `SystemCBGraph.eventuallyStable_chains`
(`FatTreeVF.valleyFree_of`).
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

namespace VF

open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTreeVF

/-- The index of `edge0_0`. -/
def e0 : Nat := ((network.find? "edge0_0").map (·.val)).getD 0

/-- `edge0_0`'s connected route for its server subnet. -/
def C0 : Route :=
  ((network.routers[e0]?.bind fun r => r.base.find? (·.network == FatTree.dst))).getD default

/-- The route `edge0_0` originates for its server subnet. -/
def R0 : Route := match network.routers[e0]? with
  | some r => match r.bgp with
    | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol .redistribute C0 with
        | .ok (some x) => x
        | _ => default
      | none => default
    | none => default
  | none => default

theorem hcheck : checkB network e0 R0 C0 = true := by native_decide

/-- Ten link-disjoint chains to each edge router, found by search (not trusted). -/
def cert (f : Fin network.size × Idx) : List Chain :=
  findChains (rootList network e0) (edgeList network) 10 f.1 f.2

theorem hcert : ((targets network).all fun f =>
    chainsOk (rootList network e0) (edgeList network) 9 f.1 f.2 (cert f)) = true := by
  native_decide

end VF

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) :=
  FatTreeVF.valleyFree_of (FatTreeVF.globalFacts_of VF.hcheck) 9 VF.cert VF.hcert F hF hk

end FatTree.Plain.K20
