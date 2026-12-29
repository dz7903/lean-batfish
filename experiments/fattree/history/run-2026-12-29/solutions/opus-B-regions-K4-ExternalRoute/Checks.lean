import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.CBGraph.Bgp
import experiments.fattree.runs.trial.PolicySound
import experiments.fattree.runs.trial.Explore

/-!
# The checks on the network, computed

The tiers of the routers, the ASes above each router, the AS-path regexes of the configurations and
their classes (`table`), the oracles they give to the abstract evaluator, and the conditions on links
(`linkOK`: what crosses a link fits the receiver's interface; `edgeOK`: every route of the sender's
interface crosses it).
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model

/-! ## Regexes -/

def U : String := "(,|\\{|\\}|^|$| )"

/-- What a regex of the configurations says of a path of class `t`. -/
inductive Kind where
  /-- It matches exactly the paths of class `k`. -/
  | eq (k : Nat)
  /-- It matches only paths of class `k`. -/
  | sub (k : Nat)
  /-- It matches every path. -/
  | any
  /-- It matches only paths through an AS of the network. -/
  | internal
  deriving DecidableEq

def table : List (String × Kind) :=
  [(U ++ "64500(| [0-9]+| [0-9]+ [0-9]+)$", .eq 2),
   (U ++ "(2914 6939|6939 2914)" ++ U, .eq 4),
   (U ++ "6451[2-9]$", .sub 5),
   (U ++ "64(5[2-9]|6[0-9])[0-9]$", .sub 5),
   (U ++ "647([0-5][0-9]|6[0-7])$", .sub 5),
   (U ++ "64500" ++ U ++ "174" ++ U, .sub 1),
   (U ++ "64500" ++ U ++ "3257" ++ U, .sub 1),
   (U ++ "7018" ++ U ++ "[0-9]+" ++ U, .eq 6),
   (U ++ "7018( [0-9]+)+$", .eq 6),
   (".*", .any),
   (U ++ "[0-9][0-9][0-9][0-9][0-9][0-9]+$", .eq 3),
   (U ++ "(6451[2-9]|645[2-9][0-9]|646[0-9][0-9]|647[0-5][0-9]|6476[0-7])$", .eq 5),
   (U ++ "7018 .", .eq 6),
   (U ++ "64500$", .sub 2),
   (U ++ "64500" ++ U ++ "[0-9]+$", .sub 2),
   (U ++ "64500" ++ U ++ "[0-9]+" ++ U ++ "[0-9]+$", .sub 2),
   (U ++ "[1-9][0-9]*[0-9][0-9][0-9][0-9][0-9]$", .eq 3),
   (U ++ "2914" ++ U ++ "6939" ++ U, .sub 4),
   (U ++ "6939" ++ U ++ "2914" ++ U, .sub 4),
   (U ++ "64500 (174|3257)( [0-9 ]*)?$", .eq 1),
   (U ++ "64500( [0-9]+)?( [0-9]+)?$", .eq 2),
   (U ++ "64500" ++ U ++ "(174|3257)" ++ U, .eq 1),
   (U ++ "42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]" ++ U, .internal),
   ("[^0-9](2914 6939|6939 2914)( |$)", .eq 4)]

/-- The value of a regex on a path `N ++ 64500 :: asns` of class `t`, if known; `wan`: `N` is empty
and the ASes of `asns` are not the network's. -/
def regexVal (wan : Bool) (t : Nat) (R : String) : Option Bool :=
  match table.lookup R with
  | some (.eq k) => some (k == t)
  | some (.sub k) => if k == t then none else some false
  | some .any => some true
  | some .internal => if wan then some false else none
  | none => none

def listGo (rv : String → Option Bool) : List AsPathAccessListLine → Option Bool
  | [] => some false
  | line :: ls => match rv line.regex with
    | some true => some (line.action == .permit)
    | some false => listGo rv ls
    | none => none

def listVal (rv : String → Option Bool) (l : AsPathAccessList) : Option Bool := listGo rv l.lines.toList

/-! ## Communities -/

def atomVal (down ext : Option Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is c) => if c == Company.downTag then down else if c == Company.externalTag then ext else none
  | _ => none

def aclGo (down ext : Option Bool) : List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (act, e) :: ls => match atomVal down ext e with
    | some true => some (act == .permit)
    | some false => aclGo down ext ls
    | none => none

def commVal (down ext : Option Bool) : CommunitySetMatchExpr → Option Bool
  | .acl lines => aclGo down ext lines.toList
  | e => atomVal down ext e

/-! ## Oracles -/

/-- The prefix lists that permit only the network's own blocks. -/
def ownList (l : RouteFilterList) : Bool :=
  l.lines.all fun line => line.action != .permit ||
    Company.ownBlocks.any fun q => line.ipWildcard == IpWildcard.ofPrefix q && decide (q.len.val ≤ line.lengthRange.lo)

def orc (c : Configuration) (wan : Bool) (t : Nat) (down ext : Option Bool) : Oracle :=
  { aspl := fun n => (c.asPathAccessLists.find? n).bind (listVal (regexVal wan t))
    comm := fun n => (c.communitySetMatchExprs.find? n).bind (commVal down ext)
    pfx := fun n => if wan then (c.routeFilterLists.find? n).bind fun l => if ownList l then some false else none
      else none }

/-! ## Writes -/

def lastComms (ws : List W) : Option (Array Community) :=
  ws.foldl (fun acc w => match w with | .comms lit => some lit | _ => acc) none

def downAfter (down0 : Bool) (ws : List W) : Bool :=
  match lastComms ws with
  | some lit => down0 || lit.contains Company.downTag
  | none => down0

def litOK (ws : List W) : Bool :=
  match lastComms ws with
  | some lit => !lit.contains Bgp.noAdvertise && !lit.contains Bgp.noExport
  | none => true

def extAfter (ext0 : Bool) (ws : List W) : Bool :=
  match lastComms ws with
  | some lit => ext0 || lit.contains Company.externalTag
  | none => ext0

/-! ## Routers -/

abbrev N := Company.Regions.K4.network

def tierOf (i : Nat) : Nat := if h : i < N.size then ((Company.tier (Company.hostOf N ⟨i, h⟩)).getD 0) else 0

def isGw (i : Nat) : Bool := tierOf i == 3

def asOf (i : Nat) : Nat := ((N.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The ASes of the routers of higher tiers. -/
def above (i : Nat) : List Nat := ((List.range N.size).filter fun j => tierOf i < tierOf j).map asOf

/-! ## Links -/

/-- The outcomes of the import policy of session `s` at configuration `c`; `none` if unsupported. -/
def importOuts (c : Configuration) (O : Oracle) (s : Bgp.Session) : Option (List (Policy.Result × AS)) :=
  match s.localEnd.af.importPolicy with
  | none => some [({ value := true }, {})]
  | some name => match c.routingPolicies.find? name with
    | none => some [({ value := true }, {})]
    | some p => acallList c O 255 p.statements.toList {}

def exportOuts (c : Configuration) (O : Oracle) (s : Bgp.Session) : Option (List (Policy.Result × AS)) :=
  match c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => none
  | some p => acallList c O 255 p.statements.toList {}

def subsetB (xs ys : List Nat) : Bool := xs.all (ys.contains ·)

/-- What crosses link `l` into router `d` fits `d`'s interface. -/
def linkOK (t : Nat) (d : Nat) (l : BgpLink) : Bool :=
  if h : l.sender < N.size ∧ d < N.size then
    let u := l.sender
    let cu := (N.routers[l.sender]'h.1).config
    let cd := (N.routers[d]'h.2).config
    match exportOuts cu (orc cu false t (some !isGw u) (some true)) l.session.reverse with
    | none => false
    | some outs => outs.all fun (r, a) => !r.value || (litOK a.writes &&
        let downE := downAfter (!isGw u) a.writes
        match importOuts cd (orc cd false t (some downE) (some true)) l.session with
        | none => false
        | some outs2 => outs2.all fun (r2, a2) => !r2.value || (litOK a2.writes &&
            downAfter downE a2.writes == !isGw d &&
            (above d).contains l.session.remoteAs && subsetB (above u) (above d)))
  else false

/-- Every route of the sender's interface crosses link `l` into router `d`. -/
def edgeOK (t : Nat) (d : Nat) (l : BgpLink) : Bool :=
  if h : l.sender < N.size ∧ d < N.size then
    let u := l.sender
    let cu := (N.routers[l.sender]'h.1).config
    let cd := (N.routers[d]'h.2).config
    !(above u).contains l.session.localAs && l.session.localAs != l.session.remoteAs &&
    decide (4200000000 ≤ l.session.localAs) &&
    match exportOuts cu (orc cu false t (some !isGw u) (some true)) l.session.reverse with
    | none => false
    | some outs => outs.all fun (r, a) => r.value && litOK a.writes &&
        let downE := downAfter (!isGw u) a.writes
        match importOuts cd (orc cd false t (some downE) (some true)) l.session with
        | none => false
        | some outs2 => outs2.all fun (r2, _) => r2.value
  else false

/-! ## Gateways -/

/-- What a gateway imports from its WAN peers is accepted and fits its interface. -/
def rootOK (t : Nat) (i : Nat) : Bool :=
  if h : i < N.size then
    let c := (N.routers[i]'h).config
    isGw i && !(N.routers[i]'h).externalPeers.isEmpty &&
    (N.routers[i]'h).externalPeers.all fun (_, s) =>
      decide (4200000000 ≤ s.localAs) &&
      match importOuts c (orc c true t (some false) (some false)) s with
      | none => false
      | some outs => outs.all fun (r, a) => r.value && litOK a.writes &&
          !downAfter false a.writes && extAfter false a.writes
  else false

/-- Only gateways have peers outside the network. -/
def peersOK : Bool := (List.range N.size).all fun i => isGw i || (N.routers[i]?.map (·.externalPeers.isEmpty)).getD true

end Company.Regions.K4.Trial
