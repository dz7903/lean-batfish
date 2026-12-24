import experiments.fattree.runs.trial.Universe

/-!
# Computable checks on the network
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model

/-- The next hop of `z` resolves through a connected route of distance 0 among `r`'s base
routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c => c.network == Prefix.make nh c.network.len && c.admin == 0 &&
      c.metric == 0 && !c.nonRouting && !c.nonForwarding
  | _ => true

/-- Route `u` of `k`, sent over link `l` of `r`, arrives as a route for the destination whose
next hop resolves. -/
def routeOkB (k r : Router) (l : BgpLink) (u : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse u with
  | .ok (some e) => match Bgp.importRoute r.config l.session e with
    | .ok (some z) => z.network == FatTree.dst && resolvesB r z
    | _ => false
  | _ => false

/-- Every BGP route for the destination the sender of `l` may hold reaches `r`. -/
def linkOkB (r : Router) (l : BgpLink) : Bool :=
  r.bgp.isSome && !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
  match network.routers[l.sender]? with
  | some k => k.bgp.isSome && (U l.sender).all fun u =>
      u.network != FatTree.dst || !(u.protocol == .bgp || u.protocol == .ibgp) || routeOkB k r l u
  | none => false

def stepOkB (a b : Nat) : Bool :=
  match network.routers[b]? with
  | some r => r.bgpLinks.any fun l => l.sender == a && linkOkB r l
  | none => false

def stepsOkB : List Nat → Bool
  | a :: b :: rest => stepOkB a b && stepsOkB (b :: rest)
  | _ => true

/-- The index of `edge0_0`. -/
def origin : Nat := 108

def chainOkB (e : Nat) (c : List Nat) : Bool :=
  c.head? == some origin && c.getLast? == some e && stepsOkB c

def links : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: links (b :: rest)
  | _ => []

def disjB (c d : List Nat) : Bool :=
  (links c).all fun (a, b) => (links d).all fun (a', b') =>
    !((a == a' && b == b') || (a == b' && b == a'))

def pwB : List (List Nat) → Bool
  | [] => true
  | c :: cs => cs.all (disjB c) && pwB cs

def sendersOf (b : Nat) : List Nat :=
  ((network.routers[b]?.map (·.bgpLinks.toList.map (·.sender))).getD [])

/-- A chain from the origin to `e` through its neighbor `a`. -/
def chainVia (e a : Nat) : Option (List Nat) :=
  if stepOkB origin a then some [origin, a, e] else
  (sendersOf a).findSome? fun c =>
    (sendersOf c).findSome? fun a0 =>
      if stepOkB origin a0 && stepOkB a0 c && stepOkB c a then some [origin, a0, c, a, e] else none

def chainsFor (e : Nat) : List (List Nat) :=
  if e = origin then List.replicate 6 [origin] else
  (sendersOf e).filterMap fun a => if stepOkB a e then chainVia e a else none

def chainsCheck (e : Nat) : Bool :=
  let cs := chainsFor e
  6 ≤ cs.length && cs.all (chainOkB e) && pwB cs

def edgesCheck : Bool :=
  (List.finRange network.size).all fun i =>
    !(FatTree.tier (FatTree.hostOf network i) == some 0) || chainsCheck i.val

/-- `edge0_0` originates the destination from its connected route. -/
def originCheck : Bool :=
  match network.routers[origin]? with
  | some r => match r.bgp with
    | some p => r.base.any fun c => c.network == FatTree.dst && c.admin == 0 && c.metric == 0 &&
        !c.nonRouting && (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some y) => y.network == FatTree.dst
            | _ => false
          | none => false
    | none => false
  | none => false

/-- No announcements, aggregates or sessions with itself. -/
def routerCheck (r : Router) : Bool :=
  r.announcements.isEmpty && (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
    r.bgpLinks.all (·.sender != r.index)

end FatTree.Irregular.K12.Proof
