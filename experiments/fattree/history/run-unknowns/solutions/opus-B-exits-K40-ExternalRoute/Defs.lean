import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Abs

/-!
# The CB-graph's ingredients for the fat tree with 40 pods

Tiers, what a route for the WAN's prefix looks like at each tier (`Good`), and the checks
computed on the network: on every BGP session, what the two policies do with such a route
(`linkRes`), and on every WAN session, what the import policy does with an announcement.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section
variable (N : Network)

/-- The tier of a router: 0 edge, 1 aggregation, 2 core. -/
def tierN (i : Fin N.size) : Nat := (tier (hostOf N i)).getD 3

/-- The tier of a fabric AS (by the numbering of the README); WAN ASes are below 4200000000. -/
def asTier (a : Nat) : Nat :=
  if 4200100000 ≤ a then 2 else if (a - 4200000000) % 1000 < 200 then 1 else 0

def tenantList : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- What is known of the communities of a route for the prefix at tier `t`. -/
def knAt (S : List Nat) (t : Nat) (c : Community) : Option Bool :=
  if c = externalTag then some true
  else if c = downTag then some (decide (t < 2))
  else if c = Bgp.noExport then some false
  else if c = Bgp.noAdvertise then some false
  else match tenantList.find? (fun t' => tenantTag t' == c) with
    | some t' => some (decide (t' ∈ S))
    | none => none

/-- What is known of the communities of an announcement in order. -/
def knWan (S : List Nat) (c : Community) : Option Bool :=
  if c = externalTag then some false
  else if c = downTag then some false
  else if c = Bgp.noExport then some false
  else if c = Bgp.noAdvertise then some false
  else match tenantList.find? (fun t' => tenantTag t' == c) with
    | some t' => some (decide (t' ∈ S))
    | none => none

/-- After a policy added the communities `A`. -/
def knAdd (kn : Community → Option Bool) (A : List Community) (c : Community) : Option Bool :=
  if c ∈ A then some true else kn c

/-- The knowledge describes a route for the prefix at tier `t`. -/
def goodKn (S : List Nat) (t : Nat) (kn : Community → Option Bool) : Bool :=
  kn externalTag == some true && kn downTag == some (decide (t < 2)) &&
  kn Bgp.noExport == some false && kn Bgp.noAdvertise == some false &&
  tenantList.all fun t' => kn (tenantTag t') == some (decide (t' ∈ S))

def noPfx : PrefixSetExpr → Option Bool := fun _ => none

/-- The fabric's prefix list fails on the prefix. -/
def wanPfx : PrefixSetExpr → Option Bool
  | .named "FABRIC" => some false
  | _ => none

/-- What the two policies of the session `l` of router `v` do with a route for the prefix at
the sender: `none` if unknown, `some none` if refused, `some (some kn)` if accepted, with
what is known of its communities at `v`. -/
def linkRes (S : List Nat) (v : Fin N.size) (l : BgpLink) :
    Option (Option (Community → Option Bool)) :=
  if h : l.sender < N.size then
    let k := N.routers[l.sender]
    let s := l.session.reverse
    let tu := tierN N ⟨l.sender, h⟩
    match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => none
    | some pol =>
      match absProcess ⟨k.config, knAt S tu, noPfx⟩ pol with
      | none => none
      | some (false, _) => some none
      | some (true, A1) =>
        let kn1 := knAdd (knAt S tu) A1
        let kn1 := if s.localEnd.af.capabilities.sendCommunity then
          (fun c => if c.isStandard then kn1 c else none) else fun _ => none
        match l.session.localEnd.af.importPolicy.bind N.routers[v].config.routingPolicies.find? with
        | none => some (some kn1)
        | some ipol =>
          match absProcess ⟨N.routers[v].config, kn1, noPfx⟩ ipol with
          | none => none
          | some (false, _) => some none
          | some (true, A2) => some (some (knAdd kn1 A2))
  else none

/-- The session is safe: routes for the prefix it accepts are good at `v`. -/
def linkSafe (S : List Nat) (v : Fin N.size) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    match linkRes N S v l with
    | some none => true
    | some (some kn) => goodKn S (tierN N v) kn && tierN N v < tierN N ⟨l.sender, h⟩ &&
        l.session.isEbgp && 4200000000 ≤ l.session.remoteAs &&
        tierN N v < asTier l.session.remoteAs
    | none => false
  else false

/-- The session carries routes for the prefix down from `l.sender` to `v`. -/
def linkOpen (S : List Nat) (v : Fin N.size) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    match linkRes N S v l with
    | some (some _) => tierN N ⟨l.sender, h⟩ = tierN N v + 1 &&
        4200000000 ≤ l.session.localAs && asTier l.session.localAs = tierN N v &&
        l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut != AllowRemoteAsOut.exceptReceivedFrom
    | _ => false
  else false

/-- What the import policy of the WAN session `e` of core `v` does with an announcement in
order: it accepts it, and the route is good at the core. -/
def wanOk (S : List Nat) (v : Fin N.size) (e : Ip × Bgp.Session) : Bool :=
  match e.2.localEnd.af.importPolicy.bind N.routers[v].config.routingPolicies.find? with
  | none => false
  | some ipol =>
    match absProcess ⟨N.routers[v].config, knWan S, wanPfx⟩ ipol with
    | some (true, A) => goodKn S 2 (knAdd (knWan S) A) && e.2.isEbgp &&
        4200000000 ≤ e.2.localAs
    | _ => false

/-- The checks on router `v`. -/
def routerOk (S : List Nat) (v : Fin N.size) : Bool :=
  N.routers[v].bgpLinks.all (linkSafe N S v) &&
  N.routers[v].externalPeers.all (wanOk N S v) &&
  (N.routers[v].externalPeers.isEmpty || tierN N v == 2)

/-- An aggregation router that a core reaches. -/
def aggrReached (S : List Nat) (a : Fin N.size) : Bool :=
  N.routers[a].bgpLinks.any fun l =>
    linkOpen N S a l && (if h : l.sender < N.size then tierN N ⟨l.sender, h⟩ == 2 else false)

/-- An edge router that an aggregation router reached by a core reaches. -/
def edgeReached (S : List Nat) (v : Fin N.size) : Bool :=
  N.routers[v].bgpLinks.any fun l =>
    linkOpen N S v l && (if h : l.sender < N.size then aggrReached N S ⟨l.sender, h⟩ else false)

/-- All checks for the tenants `S`. -/
def allOk (S : List Nat) : Bool :=
  (List.finRange N.size).all fun v =>
    routerOk N S v && (tierN N v != 0 || edgeReached N S v) &&
    (tierN N v != 2 || !N.routers[v].externalPeers.isEmpty)

/-- The one or two tenants a prefix can be announced for. -/
def tenantSets : List (List Nat) :=
  (tenantList.map fun a => [a]) ++
    tenantList.flatMap fun a => tenantList.filterMap fun b => if a < b then some [a, b] else none

end

end FatTree.Exits.K40.Sol
