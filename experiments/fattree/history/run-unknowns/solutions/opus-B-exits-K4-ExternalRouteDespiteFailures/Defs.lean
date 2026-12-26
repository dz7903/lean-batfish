import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Comms

/-!
# What the proof computes about the fat tree with 4 pods

The communities the policies test (`T`), the profile of the routes for the prefix at each
router (`prof`), the AS numbers their paths avoid (`forb`), and what each link does to a route
of a given profile (`linkPass`), from the pure evaluator of policies.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model

abbrev N : Network := FatTree.Exits.K4.network

/-- The communities whose presence the invariant fixes. -/
def T : List Community :=
  [tenantTag 1, tenantTag 2, tenantTag 3, tenantTag 4, tenantTag 5, tenantTag 6, tenantTag 7,
   tenantTag 8, downTag, externalTag, Bgp.noExport, Bgp.noAdvertise]

/-- The tier of router `i` (3 if unknown). -/
def tierOf (i : Nat) : Nat :=
  match N.routers[i]? with
  | some r => (tier r.config.hostname).getD 3
  | none => 3

/-- The communities of `T` that a route for the prefix carries at router `i`. -/
def prof (S : List Nat) (i : Nat) : List Community :=
  S.map tenantTag ++ [externalTag] ++ (if tierOf i == 2 then [] else [downTag])

/-- The communities of `T` that an announcement from the WAN carries. -/
def wanProf (S : List Nat) : List Community := S.map tenantTag

def memOf (P : List Community) (c : Community) : Option Bool :=
  if T.contains c then some (P.contains c) else none

/-- The last communities a list of edits adds. -/
def lastL : List Edit → Option (Array Community)
  | [] => none
  | e :: es => match lastL es with
    | some L => some L
    | none => match e with
      | .comms L => some L
      | _ => none

/-- The profile after the edits. -/
def after (P : List Community) (es : List Edit) : List Community :=
  match lastL es with
  | some L => T.filter fun c => P.contains c || L.contains c
  | none => P

def sameOnT (P Q : List Community) : Bool := T.all fun c => P.contains c == Q.contains c

/-- The AS numbers of the routers of tier at most that of `i`. -/
def forb (i : Nat) : List Nat :=
  (List.range N.size).flatMap fun j =>
    if tierOf j ≤ tierOf i then (N.routers[j]!.bgpLinks.toList.map (·.session.localAs)) else []

/-- What a policy does to a route of profile `P`: whether it accepts it, and the profile after. -/
def polRes (cfg : Configuration) (P : List Community) (pol : RoutingPolicy) :
    Option (Bool × List Community) :=
  (pCall cfg (memOf P) (fun _ => false) false false policyFuel pol).map fun (r, es) =>
    (r.value, after P es)

/-- What the link `l` of router `v` does to a route for the prefix that its sender holds:
whether it gets through, and its profile at `v`. -/
def linkPass (S : List Nat) (v : Nat) (l : BgpLink) : Option (Bool × List Community) :=
  match N.routers[l.sender]?, N.routers[v]? with
  | some k, some r =>
    match k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
    | some ep =>
      match polRes k.config (prof S l.sender) ep with
      | some (true, P1) =>
        match l.session.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
        | none => some (true, P1)
        | some ip => polRes r.config P1 ip
      | some (false, _) => some (false, [])
      | none => none
    | none => none
  | _, _ => none

/-- The link keeps the invariant: what gets through has `v`'s profile, and its AS path avoids
`v`'s AS numbers. -/
def linkInvB (S : List Nat) (v : Nat) (l : BgpLink) : Bool :=
  match linkPass S v l with
  | some (true, P) => sameOnT P (prof S v) && !(forb v).contains l.session.reverse.localAs &&
      (forb v).all (forb l.sender).contains
  | some (false, _) => true
  | none => false

/-- The link carries routes for the prefix from its sender to `v`. -/
def linkLiveB (S : List Nat) (v : Nat) (l : BgpLink) : Bool :=
  match linkPass S v l with
  | some (true, _) => (forb l.sender).contains l.session.localAs &&
      l.session.localAs != l.session.reverse.localAs
  | _ => false

/-- The import of announcements from the WAN at router `v`. -/
def wanB (S : List Nat) (v : Nat) : Bool :=
  match N.routers[v]? with
  | some r => r.externalPeers.all fun e =>
      4200000000 ≤ e.2.localAs && e.2.isEbgp &&
      match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
      | some ip => match polRes r.config (wanProf S) ip with
        | some (true, P) => sameOnT P (prof S v)
        | some (false, _) => true
        | none => false
      | none => false
  | none => false

/-- The WAN's announcements for the tenants `S` get through the import at router `v`. -/
def wanAccB (S : List Nat) (v : Nat) : Bool :=
  match N.routers[v]? with
  | some r => r.externalPeers.all fun e =>
      match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
      | some ip => match polRes r.config (wanProf S) ip with
        | some (true, _) => true
        | _ => false
      | none => false
  | none => false

/-- The lists of tenants the theorem allows. -/
def allS : List (List Nat) :=
  ((List.range 8).map fun a => [a + 1]) ++
    ((List.range 8).flatMap fun a => (List.range 8).map fun b => [a + 1, b + 1])

/-! ## The CB-graph -/

open LeanBatfish.Theory IndexedCBGraph

/-- The predicates of the CB-graph: the main RIB resolves the neighbors' addresses (`res`); the
router selects a route for the prefix (`has`). -/
inductive Idx
  | res
  | has
  deriving DecidableEq, BEq, Hashable, Repr

def allFin : List (Fin N.size) := List.finRange N.size

def roots (W : List (Fin N.size)) : List (Root N.size Idx) :=
  allFin.map (fun v => { router := v, own := [], concl := .res }) ++
    (allFin.filter fun c => tierOf c.val == 2 && !W.contains c).map
      (fun c => { router := c, own := [.res], concl := .has })

def edges (S : List Nat) : List (Edge N.size Idx) :=
  allFin.flatMap fun v => N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if linkLiveB S v l then some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.res], concl := .has }
      else none
    else none

def targets : List (Fin N.size × Idx) := (allFin.filter fun v => tierOf v.val == 0).map (·, .has)

def cert (S : List Nat) (W : List (Fin N.size)) : Fin N.size × Idx → List Chain :=
  let srch := Search.make (roots W) (edges S)
  fun f => srch.findChains 2 f.1 f.2

def allW : List (List (Fin N.size)) := [] :: allFin.map ([·])

def chainsCheckFor (S : List Nat) : Bool :=
  let E := edges S
  allW.all fun W =>
    let R := roots W
    let srch := Search.make R E
    targets.all fun f => chainsOk R E (1 - W.length) f.1 f.2 (srch.findChains 2 f.1 f.2)

def chainsCheck : Bool := allS.all chainsCheckFor

end FatTree.Sol
