import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Checks

/-!
# The fat tree with 12 pods, policy `plain`: the data of the proof and its checks
-/

namespace FatTreeTrial.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Plain.K12

/-- The router with hostname `h`. -/
def idx (h : String) : Nat := (network.routers.findIdx? (·.config.hostname == h)).getD 0

def e0 : Nat := idx "edge0_0"

/-- The connected route of `edge0_0` to its servers. -/
def C0 : Route := (network.routers[e0]!.base.find? (·.network == FatTree.dst)).getD default

/-- The route `edge0_0` originates for its servers. -/
def R0 : Route :=
  match network.routers[e0]!.bgp with
  | some p =>
    match (p.redistributionPolicy.bind network.routers[e0]!.config.routingPolicies.find?) with
    | some pol =>
      match Bgp.redistribute network.routers[e0]!.config p pol .redistribute C0 with
      | .ok (some y) => y
      | _ => default
    | none => default
  | none => default

/-- One round of Bellman-Ford toward `e0`. -/
def relax (d : Array Nat) : Array Nat :=
  network.routers.mapIdx fun i r =>
    r.bgpLinks.foldl (fun m l => min m (d.getD l.sender 1000 + 1)) (d.getD i 1000)

def Dtab : Array Nat :=
  (List.range 8).foldl (fun d _ => relax d) ((Array.replicate network.size 1000).set! e0 0)

/-- The distance of each router from `e0`. -/
def D (i : Nat) : Nat := Dtab.getD i 1000

def asTab : Array (Nat × Nat) :=
  network.routers.flatMap fun r => r.bgpLinks.map fun l => (l.session.localAs, D r.index)

/-- The distance of the router of AS `a`. -/
def dA (a : Nat) : Nat := ((asTab.find? (·.1 == a)).map (·.2)).getD 1000

theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem routersB_ok : routersB network FatTree.dst e0 C0 = true := by native_decide
theorem linksB_ok : linksB network D dA = true := by native_decide
theorem e0B_ok : e0B network FatTree.dst e0 C0 R0 D = true := by native_decide

/-! ## Paths to the edge routers -/

/-- The path from `e0` to `edge<p>_<x>` through aggregation index `g` (without `e0`). -/
def pathOf (p x g : Nat) : List Nat :=
  if p = 0 then (if x = 0 then [] else [idx s!"aggr0_{g}", idx s!"edge0_{x}"])
  else [idx s!"aggr0_{g}", idx s!"core{6 * g}", idx s!"aggr{p}_{g}", idx s!"edge{p}_{x}"]

def edgeRouters : List (Nat × Nat) :=
  (List.range 12).flatMap fun p => (List.range 6).map fun x => (p, x)

def hasEdge : List Nat → Nat → Nat → Bool
  | a :: b :: rest, u, v => (a == u && b == v) || (a == v && b == u) || hasEdge (b :: rest) u v
  | _, _, _ => false

/-- The group of link `(u, v)` for the paths to `edge<p>_<x>`. -/
def grp (p x : Nat) (u v : Nat) : Option Nat :=
  (List.range 6).find? fun g => hasEdge (e0 :: pathOf p x g) u v

def pathsB : Bool :=
  edgeRouters.all fun (p, x) => (List.range 6).all fun g =>
    chainFrom network e0 D e0 (pathOf p x g) && inGroup (grp p x) g e0 (pathOf p x g) &&
    (e0 :: pathOf p x g).getLast? == some (idx s!"edge{p}_{x}")

theorem pathsB_ok : pathsB = true := by native_decide

def edgesB : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then
      FatTree.tier (FatTree.hostOf network ⟨i, h⟩) != some 0 ||
        edgeRouters.any fun (p, x) => idx s!"edge{p}_{x}" == i
    else true

theorem edgesB_ok : edgesB = true := by native_decide

end FatTreeTrial.K12
