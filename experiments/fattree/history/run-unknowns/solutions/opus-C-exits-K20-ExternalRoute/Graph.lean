import experiments.fattree.runs.trial.Defs

/-!
# The CB-graph of the 20-pod fat tree for an external prefix

Indices: `false` for "the next hops of the router's sessions resolve in its main RIB", `true`
for "the router selects a route for the prefix, active in its main RIB".
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

set_option maxRecDepth 100000

def AOf (i : Nat) : Route → Prop := AOfIn network i

def PI (S : List Nat) (i : Nat) (r : Route) : Prop := PIn network S i r

/-- The addresses router `v` hears its BGP neighbors from. -/
def needIps (v : Nat) : List Ip :=
  (network.routers[v]?.map fun r =>
    r.bgpLinks.toList.map (·.session.remoteIp) ++ r.externalPeers.toList.map (·.1)).getD []

/-- The converged predicates. -/
def QQ (p : Prefix) (v : Fin network.size) : Bool → RouterState → Prop
  | false, x => ∀ ip ∈ needIps v, Bgp.resolvable (Rib.ofRoutes x.main) ip = true
  | true, x => ∃ r ∈ x.bgpBest, r.network = p ∧ (Rib.ofRoutes x.main).isActive r = true

/-- The tenants `S` as eight bits. -/
def bitsOf (S : List Nat) : List Bool := (List.range 8).map fun t => S.contains (t + 1)

/-- A link closed to the tenants `c` is open to the tenants of `bits`. -/
def openFor (bits : List Bool) (c : List Nat) : Bool := c.all fun t => !(bits.getD (t - 1) false)

def fin? (N : Network) (i : Nat) : Option (Fin N.size) :=
  if h : i < N.size then some ⟨i, h⟩ else none

def allFin (N : Network) : List (Fin N.size) := (List.range N.size).filterMap (fin? N)

def rootsIn (N : Network) : List (Root N.size Bool) :=
  (allFin N).flatMap fun v =>
    { router := v, own := [], concl := false } ::
      (if tierIn N v.val == 2 then [{ router := v, own := [false], concl := true }] else [])

/-- The down-links `(u, v)` and the tenants each is closed to. -/
def downInfo (N : Network) : List (Fin N.size × Fin N.size × List Nat) :=
  (allFin N).flatMap fun v =>
    (((N.routers[v.val]?.map (·.bgpLinks.toList)).getD []).filterMap fun l =>
      if isDownIn N l.sender v.val then (fin? N l.sender).map fun u => (u, v, closedOf l.sender v.val)
      else none)

def edgesOf {n : Nat} (info : List (Fin n × Fin n × List Nat)) (bits : List Bool) :
    List (Edge n Bool) :=
  info.filterMap fun (u, v, c) =>
    if openFor bits c then some { src := u, prem := true, dst := v, own := [false], concl := true }
    else none

def targetsIn (N : Network) : List (Fin N.size × Bool) :=
  ((allFin N).filter fun v => tierIn N v.val == 0).map (·, true)

/-- The tenant bit-vectors of one or two tenants. -/
def smallBits : List (List Bool) :=
  ((List.range 8).map fun a => bitsOf [a + 1]) ++
    ((List.range 8).flatMap fun a => ((List.range 8).filter (a < ·)).map fun b => bitsOf [a + 1, b + 1])

/-- Every target ends a chain from the CB-roots, for every tenant bit-vector of `smallBits`. -/
def chainsCheckIn (N : Network) : Bool :=
  let R := rootsIn N
  let info := downInfo N
  let T := targetsIn N
  smallBits.all fun bits =>
    let E := edgesOf info bits
    let S := Search.make R E
    T.all fun f => chainsOk R E 0 f.1 f.2 (S.findChains 1 f.1 f.2)

def rootsL : List (Root network.size Bool) := rootsIn network
def edgesL (bits : List Bool) : List (Edge network.size Bool) := edgesOf (downInfo network) bits
def targetsL : List (Fin network.size × Bool) := targetsIn network

end FatTree.Exits.K20.Sol
