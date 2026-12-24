import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Wan

/-!
# What the routers can hold for the destination, computed

`U i` lists every route router `i` may ever hold for the destination `dst`: the closure of
`edge0_0`'s connected route under redistribution and BGP export and import along every
session. The checks below are evaluated (`native_decide`) on the network.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

abbrev N : Network := network

/-- The block: the destination alone. -/
def blk (p : Prefix) : Bool := decide (p = FatTree.dst)

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

/-- The attribute policy of a generated route, as `Router.exportPairs` looks it up. -/
def genPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the closure. -/
def round (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let base := r.base.filter (blk ·.network)
    let redist := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.flatMap fun x =>
              if blk x.network then optRoute (Bgp.redistribute r.config p pol mech x) else #[]
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k =>
        let s := l.session.reverse
        (U.getD l.sender #[]).flatMap fun x =>
          if !blk x.network then #[] else
          let imp (e : EvalM (Option Route)) := match e with
            | .ok (some y) => optRoute (Bgp.importRoute r.config l.session y)
            | _ => #[]
          imp (Bgp.exportRoute k.config s x) ++
            (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (genPol k)))
      | none => #[]
    addAll cur (base ++ redist ++ recv)

def closureU : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n+1 => round (closureU n)

/-- The routes each router may hold for the destination. -/
def Utab : Array (Array Route) := closureU 16

def U (i : Nat) : Array Route := Utab.getD i #[]

/-- No announcement from outside is needed in the block. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- The origin, `edge0_0`. -/
def origin : Nat := 12

/-- `edge0_0`'s connected route for the destination. -/
def c0 : Route := ((N.routers.getD origin default).base.find? (blk ·.network)).getD default

/-! ## Valley-free routes -/

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyFreeB (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-! ## Links -/

/-- Over link `l` into router `v`, the export of `x` by the sender (from its BGP RIB, or from
its main RIB) is imported, with the session's remote address as next hop. -/
def sendOkB (v : Nat) (l : BgpLink) (fromMain : Bool) (x : Route) : Bool :=
  let k := N.routers.getD l.sender default
  let s := l.session.reverse
  let e := if fromMain then Bgp.exportMainRibRoute k.config s x (genPol k)
    else Bgp.exportRoute k.config s x
  match e with
  | .ok (some e) =>
    match Bgp.importRoute (N.routers.getD v default).config l.session e with
    | .ok (some z) => z.nextHop == .ip l.session.remoteIp
    | _ => false
  | _ => false

/-- Link `l` into `v` carries the destination: whatever its sender may select for it, except
the origin's connected route, which is not a BGP route, is exported and imported. The origin
exports only the routes it originated itself. -/
def linkOkB (v : Nat) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths && v != origin &&
  (U l.sender).all fun x => !blk x.network || (l.sender == origin && x == c0) ||
    ((l.sender != origin || x.bgp.map (·.receivedFrom) == some .self) && sendOkB v l false x)

/-- A link from `k` to `v` that carries the destination. -/
def edgeB (k v : Nat) : Bool :=
  (N.routers.getD v default).bgpLinks.any fun l => l.sender == k && linkOkB v l

end FatTree.Open.K4.Sol
