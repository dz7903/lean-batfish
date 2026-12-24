import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# The routes each router may hold for the destination

`table`: for each router, the routes for the destination it may hold, computed by closure: the
base routes, what it redistributes, and what it imports from what its neighbors may hold.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model FatTree

def blk (p : Prefix) : Bool := p == dst

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun acc y => if blk y.network && !acc.contains y then acc.push y else acc) acc

/-- What router `r` originates from a route `x` of its main RIB. -/
def originated (r : Router) (x : Route) : Array Route :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => acc ++ optRoute (Bgp.redistribute r.config p pol mech x)
      | none => acc
  | none => #[]

/-- What `r` receives over link `l` (from `k`) of route `x` of `k`. -/
def received (k : Router) (r : Router) (l : BgpLink) (x : Route) : Array Route :=
  let s := l.session.reverse
  let imp : EvalM (Option Route) → Array Route := fun e => match e with
    | .ok (some y) => optRoute (Bgp.importRoute r.config l.session y)
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

def stepTable (T : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r =>
    let cur := T.getD r.index #[]
    let acc := addAll cur r.base
    let acc := cur.foldl (fun acc x => if blk x.network then addAll acc (originated r x) else acc) acc
    r.bgpLinks.foldl (init := acc) fun acc l =>
      match network.routers[l.sender]? with
      | some k => (T.getD l.sender #[]).foldl (fun acc x =>
          if blk x.network then addAll acc (received k r l x) else acc) acc
      | none => acc

def closure : Nat → Array (Array Route) → Array (Array Route)
  | 0, T => T
  | n + 1, T => let T' := stepTable T; if T' == T then T else closure n T'

def table : Array (Array Route) := closure 30 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := table.getD i #[]

/-! ## Checks -/

def R (i : Nat) : Router := network.routers.getD i default

/-- The router with index `e00`, `edge0_0`, originates the destination. -/
def e00 : Nat := 108

def selfB (w : Route) : Bool := w.bgp.map (·.receivedFrom) == some .self

def goodB (i : Nat) (b : Route) : Bool := i != e00 || selfB b

def resolvesB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && !c.nonForwarding && c.network == Prefix.make nh c.network.len

def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || resolvesB r nh
  | _ => true

/-- Every route for the destination that router `l.sender` may select and export to `i` over
`l` is accepted, with a next hop that resolves. -/
def linkGood (i : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | some k => (U l.sender).all fun x => !blk x.network || !goodB l.sender x ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute (R i).config l.session e with
        | .ok (some z) => nhOk (R i) z
        | _ => false
      | _ => false
  | none => false

def depthStep (D : Array Nat) : Array Nat :=
  (Array.range network.size).map fun i =>
    if i == e00 then 1 else
    (R i).bgpLinks.foldl (init := D.getD i 0) fun d l =>
      let dk := D.getD l.sender 0
      if dk != 0 && linkGood i l && (d == 0 || dk + 1 < d) then dk + 1 else d

def depthsN : Nat → Array Nat → Array Nat
  | 0, D => D
  | n + 1, D => let D' := depthStep D; if D' == D then D else depthsN n D'

def depths : Array Nat := depthsN 20 (Array.replicate network.size 0)

def depth (i : Nat) : Nat := depths.getD i 0

def par (i : Nat) : Option BgpLink :=
  (R i).bgpLinks.find? fun l => depth l.sender + 1 == depth i && depth l.sender != 0 && linkGood i l

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (x : Route) : Bool :=
  match pathTiers network i x with
  | some l => upDownB l
  | none => false

def menu : Nat → Ip → Array Route := fun _ _ => #[]

def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

def redistOf (r : Router) (p : BgpProcess) (nm : Option String × OriginMechanism) (x : Route) :
    EvalM (Option Route) :=
  match nm.1.bind r.config.routingPolicies.find? with
  | some pol => Bgp.redistribute r.config p pol nm.2 x
  | none => .ok none

/-- The checks on router `i`. -/
def routerCheck (i : Fin network.size) : Bool :=
  let r := R i.val
  r.index == i.val &&
  network.routerOkB r &&
  network.blockRouterCheck blk U menu r &&
  fwdRouterB r &&
  r.bgpLinks.all (·.sender < network.size) &&
  (U i.val).all (fun x => !blk x.network || vfB i x) &&
  r.config.exportBgpFromBgpRib &&
  depth i.val != 0 &&
  (match r.bgp with
    | some p =>
      !(Bgp.ribSettings p).multipath &&
      (if i.val == e00 then
        r.base.any (fun c => !c.nonRouting && c.network == dst) &&
        (U i.val).all (fun x => !blk x.network || x.nonRouting ||
          (bgpOrigination r.config p).any fun nm => match redistOf r p nm x with
            | .ok (some z) => z.network == dst && selfB z
            | _ => false) &&
        (U i.val).all (fun x => !blk x.network ||
          (bgpOrigination r.config p).all fun nm => match redistOf r p nm x with
            | .ok (some w) => selfB w
            | _ => true) &&
        (U i.val).all (fun c => !blk c.network || selfB c ||
          (U i.val).all fun s => !blk s.network || !selfB s ||
            (hlocB (Bgp.ribSettings p) c s && hlocB (Bgp.ribSettings p) s c &&
              decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0)))
      else
        r.base.all (outsideB blk ·.network) &&
        (U i.val).all (fun x => !blk x.network || !x.nonRouting) &&
        (par i.val).isSome)
    | none => false)

def allChecks : Bool := network.stepCheck && (List.finRange network.size).all routerCheck

end FatTree.Irregular.K12.Trial
