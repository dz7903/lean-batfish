import experiments.fattree.runs.trial.Moves
import experiments.fattree.spec.Spec

/-! # Computable checks on a network

Facts about the routers of a network, as booleans that `native_decide` can evaluate on the
fat tree's model. -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-- The tier of a router by its hostname: 0 edge, 1 aggregation, 2 core, 3 other. -/
def roleOf (r : Router) : Nat := (tier r.config.hostname).getD 3

/-- The communities the policies test. -/
def tenantsKnown (S : List Nat) : List (Community × Bool) :=
  (List.range 8).map fun t => (tenantTag (t + 1), S.contains (t + 1))

/-- What a route for the prefix carries at a router of tier `τ`: the communities of the
tenants `S`, `externalTag`, and `downTag` below the cores. -/
def knownAt (τ : Nat) (S : List Nat) : List (Community × Bool) :=
  [(downTag, τ != 2), (externalTag, true), (Bgp.noExport, false), (Bgp.noAdvertise, false)] ++
    tenantsKnown S

/-- What an announcement from the WAN carries (`InOrder`). -/
def knownWan (S : List Nat) : List (Community × Bool) :=
  [(downTag, false), (externalTag, false), (Bgp.noExport, false), (Bgp.noAdvertise, false)] ++
    tenantsKnown S

/-- The memberships after a policy run that did `a` to the communities. -/
def predict (known : List (Community × Bool)) (a : AState) : List (Community × Bool) :=
  known.map fun (c, v) => (c, match a with
    | none => v
    | some (inc, lits) => (inc && v) || lits.contains c)

/-- The tenant sets: one or two of the 8 tenants. -/
def tenantSets : List (List Nat) :=
  ((List.range 8).map fun t => [t + 1]) ++
    ((List.range 8).flatMap fun a => ((List.range 8).filter (a < ·)).map fun b => [a + 1, b + 1])

def importOkB (c : Configuration) (s : Bgp.Session) : Bool :=
  s.isEbgp && !Policy.useOutputAttributesFor c

def sessionOkB (c : Configuration) (s : Bgp.Session) : Bool :=
  s.isEbgp && s.localEnd.af.capabilities.sendCommunity &&
    !s.localEnd.af.capabilities.sendExtendedCommunity &&
    (match s.localEnd.af.capabilities.allowRemoteAsOut with | .always => true | _ => false) &&
    !Policy.useOutputAttributesFor c

/-- What a route for the prefix becomes over link `l` into router `r`, from a router `k`
whose routes for it carry `known`: `some kn` if it gets through with memberships `kn`, `none`
if it is dropped; `false` (outer `none`) when the analysis fails. -/
def overLink (k r : Router) (l : BgpLink) (known : List (Community × Bool)) :
    Option (Option (List (Community × Bool))) :=
  match absExport k.config l.session.reverse known with
  | none => none
  | some (false, _) => some none
  | some (true, a) =>
    let kn1 := predict known a
    match absImport r.config l.session kn1 with
    | none => none
    | some (false, _) => some none
    | some (true, a') => some (some (predict kn1 a'))

/-- Safety of link `l` into router `r` for the tenants `S`: what gets through carries what
routes at `r`'s tier carry, and comes down from a core to an aggregation router or from an
aggregation router to an edge router (cores receive nothing). -/
def linkSafeB (N : Network) (r : Router) (l : BgpLink) (S : List Nat) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    sessionOkB k.config l.session.reverse && sessionOkB r.config l.session &&
    match overLink k r l (knownAt (roleOf k) S) with
    | none => false
    | some none => true
    | some (some kn) => kn == knownAt (roleOf r) S &&
        ((roleOf r == 1 && roleOf k == 2 && decide (4200100000 ≤ l.session.reverse.localAs)) ||
         (roleOf r == 0 && roleOf k == 1))

end FatTreeProof
