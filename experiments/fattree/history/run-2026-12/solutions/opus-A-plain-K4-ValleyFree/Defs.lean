import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import LeanBatfishLib

/-! Computed data for the proof: the routes each router can hold for the destination. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == dst

/-- Import at `r` over `l` of the export of `x` by the sender. -/
def imp (r : Router) (l : BgpLink) (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some e) =>
    match Bgp.importRoute r.config l.session e with
    | .ok (some z) => #[z]
    | _ => #[]
  | _ => #[]

/-- What router `r` receives over `l` of route `x` of the sender, as `sendFitsB` checks it. -/
def ie (r : Router) (l : BgpLink) (x : Route) : Array Route :=
  match network.routers[l.sender]? with
  | none => #[]
  | some k =>
    imp r l (Bgp.exportRoute k.config l.session.reverse x) ++
    (if x.isBgpRoute then #[] else imp r l (Bgp.exportMainRibRoute k.config l.session.reverse x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- The routes router `k`'s base and origination give in the block. -/
def own (k : Router) : Array Route :=
  let base := k.base.filter (blk ·.network)
  let orig := match k.bgp with
    | none => #[]
    | some p => (bgpOrigination k.config p).foldl (init := #[]) fun acc (name, mech) =>
      match name.bind k.config.routingPolicies.find? with
      | none => acc
      | some pol => base.foldl (init := acc) fun acc x =>
        match Bgp.redistribute k.config p pol mech x with
        | .ok (some y) => acc.push y
        | _ => acc
  base ++ orig

/-- Propagate route `x` held by router `k` to its neighbors, recursively (`fuel` bounds the
depth), adding what each receives to `acc`. -/
def spread : Nat → Nat → Route → Array (Array Route) → Array (Array Route)
  | 0, _, _, acc => acc
  | fuel + 1, k, x, acc =>
    (List.range network.size).foldl (init := acc) fun acc i =>
      let r := network.routers[i]!
      r.bgpLinks.foldl (init := acc) fun acc l =>
        if l.sender == k then
          (ie r l x).foldl (init := acc) fun acc z => spread fuel i z (acc.modify i (·.push z))
        else acc

def Uarr : Array (Array Route) :=
  (List.range network.size).foldl (init := Array.replicate network.size #[]) fun acc k =>
    let r := network.routers[k]!
    let os := own r
    os.foldl (init := acc.modify k (· ++ os)) fun acc x => spread 25 k x acc

def U (i : Nat) : Array Route := Uarr[i]!

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The import at `r` over `l` of the export (from the BGP RIB) of `x`. -/
def ieOpt (r : Router) (l : BgpLink) (x : Route) : Option Route :=
  match network.routers[l.sender]? with
  | none => none
  | some k =>
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) =>
      match Bgp.importRoute r.config l.session e with
      | .ok (some z) => some z
      | _ => none
    | _ => none

/-- AS-path length, as `prefCmp` compares it. -/
def plen (r : Route) : Nat := (r.bgp.getD {}).asPath.length

/-- Hop distance from `edge0_0` (index 12). -/
def d (i : Nat) : Nat :=
  if i = 12 then 0 else if i = 0 ∨ i = 1 then 1 else if i = 13 ∨ (8 ≤ i ∧ i ≤ 11) then 2
  else if i ≤ 7 then 3 else 4

def dstU (i : Nat) : Array Route := (U i).filter (blk ·.network)

def conn : Route := ((dstU 12).filter (!·.nonRouting))[0]!
def orig : Route := ((dstU 12).filter (·.nonRouting))[0]!

/-- The routes a router holds for the destination once it has converged. -/
def S (i : Nat) : Array Route := if i = 12 then dstU 12 else (dstU i).filter (plen · == d i)

/-- The routes it selects then. -/
def G (i : Nat) : Array Route := if i = 12 then #[orig] else S i

def menu : Nat → Ip → Array Route := fun _ _ => #[]

def chkGlobal : Bool :=
  network.size == 20 && network.stepCheck &&
  network.routers.all (fun r => network.blockRouterCheck blk U menu r)

def bgpOk (r : Router) : Bool :=
  match r.bgp with
  | some p => r.config.exportBgpFromBgpRib && !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
  | none => false

def isGood (i k : Nat) : Bool := d k + 1 == d i

def rt (i : Nat) : Router := network.routers[i]!

def cBasic (i : Nat) : Bool :=
  (rt i).index == i && bgpOk (rt i) && (rt i).ospfLinks.isEmpty && (rt i).isisLinks.isEmpty &&
  (rt i).announcements.isEmpty && (rt i).bgpLinks.all (fun l => l.sender < 20) &&
  (G i).all (fun x => (S i).contains x) && (S i).all (fun x => blk x.network) &&
  (rt i).conditionalStatics.isEmpty && (rt i).vrf.generatedRoutes.isEmpty && (rt i).ospf.isNone &&
  (rt i).isis.isNone && (rt i).config.keepsAdmin && (rt i).externalPeers.isEmpty &&
  (rt i).bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- Next hops of what the router receives resolve through connected link prefixes. -/
def cResolve (i : Nat) : Bool :=
  (rt i).bgpLinks.all fun l => (rt i).base.any fun c => !c.nonRouting &&
    c.network == Prefix.make l.session.remoteIp c.network.len && c.admin == 0 &&
    (rt i).base.all fun y => y.network != c.network || !y.nonForwarding

def c12 : Bool :=
  (rt 12).bgpLinks.all (fun l => (dstU l.sender).all fun x => (ie (rt 12) l x).isEmpty) &&
  (dstU 12).all (fun y => y == conn || y == orig) && !conn.nonRouting && orig.nonRouting &&
  (orig.bgp.map (·.receivedFrom)) == some .self && (rt 12).base.contains conn && conn.network == dst &&
  (match (rt 12).bgp with
   | some p => (bgpOrigination (rt 12).config p).any fun (name, mech) =>
      match name.bind (rt 12).config.routingPolicies.find? with
      | some pol => match Bgp.redistribute (rt 12).config p pol mech conn with
        | .ok (some o) => o.network == dst
        | _ => false
      | none => false
   | none => false)

def cRoutes (i : Nat) : Bool :=
  (rt i).base.all (fun c => !blk c.network) &&
  (dstU i).all (fun x => x.isBgpRoute && !x.nonRouting && d i ≤ plen x &&
    !(x.bgp.getD {}).isTrackableLocal)

def cDom (i : Nat) : Bool :=
  (dstU i).all fun c => !(d i < plen c) ||
    (S i).all fun s => decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0)

def cFrom (i : Nat) : Bool :=
  (rt i).bgpLinks.all (fun l => (dstU l.sender).all fun x => (ie (rt i) l x).all fun y =>
    (y.bgp.map (·.receivedFrom)) == some (.ip l.session.remoteIp)) &&
  (rt i).bgpLinks.all (fun l => (rt i).bgpLinks.all fun l' =>
    l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender)

def cGood (i : Nat) : Bool :=
  (rt i).bgpLinks.any (fun l => isGood i l.sender) &&
  (rt i).bgpLinks.all (fun l => !isGood i l.sender ||
    ((S l.sender).all (fun x => (ie (rt i) l x).all fun y =>
        plen y == d i && y.nextHop == .ip l.session.remoteIp && blk y.network) &&
     (G l.sender).all (fun x => (ieOpt (rt i) l x).isSome)))

def cOther (i : Nat) : Bool := cRoutes i && cDom i && cFrom i && cGood i

def chkRouter (i : Nat) : Bool :=
  cBasic i && cResolve i && (if i = 12 then c12 else cOther i)


end FatTree.Plain.K4.Sol
