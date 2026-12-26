import experiments.fattree.spec.Spec
import experiments.fattree.runs.trial.PolicyAbs

/-!
# Checks computed on the network

What the proof needs of the configurations, as boolean functions of a network that
`native_decide` evaluates.
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Model

/-! ## Tiers and AS numbers -/

def tierOf (r : Router) : Nat := (tier r.config.hostname).getD 3

def isCoreAs (a : Nat) : Bool := 4200100000 ≤ a && a < 4200100100

def isAggrAs (a : Nat) : Bool :=
  4200000000 ≤ a && a < 4200020000 && 100 ≤ (a - 4200000000) % 1000 && (a - 4200000000) % 1000 < 110

/-- The AS numbers a route for the prefix may carry at a router of tier `τ`. -/
def asOk (τ : Nat) (a : Nat) : Bool :=
  a < 4200000000 || (τ ≤ 1 && isCoreAs a) || (τ = 0 && isAggrAs a)

/-! ## What the abstract interpreter knows -/

def tenants (S : List Nat) : List (Community × Bool) :=
  [(tenantTag 1, S.contains 1), (tenantTag 2, S.contains 2), (tenantTag 3, S.contains 3),
   (tenantTag 4, S.contains 4), (tenantTag 5, S.contains 5), (tenantTag 6, S.contains 6),
   (tenantTag 7, S.contains 7), (tenantTag 8, S.contains 8)]

/-- The communities whose presence the proof tracks, with their presence on a good route of a
router of tier `τ` for the tenants `S`. -/
def tracked (τ : Nat) (S : List Nat) : List (Community × Bool) :=
  tenants S ++
  [(externalTag, true), (downTag, τ != 2), (Bgp.noExport, false), (Bgp.noAdvertise, false)]

/-- The communities of an announcement in order, for the tenants `S`. -/
def trackedWan (S : List Nat) : List (Community × Bool) :=
  tenants S ++
  [(externalTag, false), (downTag, false), (Bgp.noExport, false), (Bgp.noAdvertise, false)]

def envOf (l : List (Community × Bool)) (pfx : String → Option Bool) : AEnv :=
  ⟨fun x => l.lookup x, pfx⟩

/-- A route-filter list all of whose permit lines are within the fabric's blocks. -/
def fabricSafe (l : RouteFilterList) : Bool :=
  l.lines.all fun line => line.action != .permit ||
    fabricBlocks.any fun q =>
      ((line.ipWildcard.wildcardMask &&& ~~~(~~~(netmask q.len))) == 0) &&
      ((line.ipWildcard.ip.bits ||| ~~~(netmask q.len)) == (q.addr.bits ||| ~~~(netmask q.len))) &&
      q.len.val ≤ line.lengthRange.lo

def pfxEnv (c : Configuration) (n : String) : Option Bool :=
  match c.routeFilterLists.find? n with
  | some l => if fabricSafe l then some false else none
  | none => none

/-- What is known of the communities after export with outcome `w`, from what was known
before. -/
def afterExport (k : AEnv) (w : W) : AEnv :=
  ⟨fun x => if x.isStandard then
      (match w with
       | some lit => if lit.contains x then some true else k.comm x
       | none => k.comm x)
    else none, fun _ => none⟩

/-- The communities of the final route meet those of a good route. -/
def finalOk (k : AEnv) (w : W) (goal : List (Community × Bool)) : Bool :=
  goal.all fun (x, b) =>
    (match w with
     | some lit => if lit.contains x then some true else k.comm x
     | none => k.comm x) == some b

def policyOf (c : Configuration) (name : Option String) : Option RoutingPolicy :=
  name.bind c.routingPolicies.find?

/-- All outcomes of the import (no policy: the route as received). `accept`: every outcome
accepts. -/
def importCheck (c : Configuration) (pol : Option RoutingPolicy) (k : AEnv)
    (goal : List (Community × Bool)) (accept : Bool) : Bool :=
  match pol with
  | none => finalOk k none goal
  | some p => match aCallPolicy c k policyFuel p none with
    | none => false
    | some outs => outs.all fun (w, r) => (!r.value || finalOk k w goal) && (!accept || r.value)

/-- The link of `i` from `k` over session `s` (seen from `i`): what `k` sends of a good route
and `i` accepts is good at `i`; with `accept`, it always gets through. -/
def linkCheck (k i : Router) (s : Bgp.Session) (S : List Nat) (accept : Bool) : Bool :=
  let ek := envOf (tracked (tierOf k) S) (fun _ => none)
  match policyOf k.config (some s.reverse.localEnd.af.exportPolicy) with
  | none => false
  | some pe => match aCallPolicy k.config ek policyFuel pe none with
    | none => false
    | some outs => outs.all fun (w, r) =>
        (!r.value || (importCheck i.config (policyOf i.config s.localEnd.af.importPolicy)
          (afterExport ek w) (tracked (tierOf i) S) accept &&
          asOk (tierOf i) s.remoteAs &&
          decide (tierOf i ≤ tierOf k))) &&
        (!accept || r.value)

end FatTree.Proof
