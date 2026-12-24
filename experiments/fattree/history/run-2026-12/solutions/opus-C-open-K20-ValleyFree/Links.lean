import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links, by the SMT solver

Two tables of links, each proved by `link_classes`:

* `keepT`: every BGP session, for every route of the sender's interface, the transfer gives
  only routes of the receiver's interface (BGP routes; and for `edge0_0`, which exports its
  main-RIB routes too, the direct export of main-RIB routes);
* `delivT`: the sessions along which the destination is propagated (`delivers`), the transfer
  of a BGP route of the sender's interface delivers a route of the receiver's interface, whose
  next hop is the sender's address on the session.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The label of a session for `keepT`: the roles of the sender and the receiver, and whether
the condition is about the direct export of a main-RIB route. -/
abbrev KLabel := Role × Role × Bool

/-- An entry of `keepT` for each BGP session of the network, and one more for main-RIB routes
on the sessions of `edge0_0`. -/
def keepEntries (v : Nat) (l : BgpLink) : List (LinkSpec KLabel) :=
  let s := role l.sender
  { sender := l.sender, receiver := v, session := l.session, label := (s, role v, false) } ::
  (if s == .origin then
    [{ sender := l.sender, receiver := v, session := l.session, main := true,
       label := (s, role v, true) }]
   else [])

def keepLinks : List (LinkSpec KLabel) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]?.map (·.bgpLinks.toList)).getD [] |>.flatMap (keepEntries v)

/-- The precondition of `keepT`: the sender's interface, and a BGP route (or, for main-RIB
entries, a route that is not one). -/
def PreK : KLabel → Route → Prop
  | (s, _, false), r => PR s r ∧ r.bgp.isSome = true
  | (s, _, true), r => PR s r ∧ r.bgp.isNone = true

def keepT : LinkTable KLabel where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := keepLinks
  Pre := PreK
  Post l _ o := ∀ z, o = some z → PR l.2.1 z ∧ z.bgp.isSome = true
  Err _ _ := True

set_option maxHeartbeats 4000000 in
link_classes keepOk : keepT unfolding [PreK, PR, DOWN, Route.asPath, Route.communities,
  Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some,
  Option.isSome_none, Option.isNone_some, Option.isNone_none]

/-- The sessions along which the destination is propagated: up from `edge0_0` to its pod's
aggregation routers and to the cores, and down from there. -/
def delivers : Role → Role → Bool
  | .origin, .podAggr | .podAggr, .core | .podAggr, .podEdge | .core, .aggr | .aggr, .edge => true
  | _, _ => false

def delivEntries (v : Nat) (l : BgpLink) : List (LinkSpec (Role × Role)) :=
  if delivers (role l.sender) (role v) then
    [{ sender := l.sender, receiver := v, session := l.session, label := (role l.sender, role v) }]
  else []

def delivLinks : List (LinkSpec (Role × Role)) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]?.map (·.bgpLinks.toList)).getD [] |>.flatMap (delivEntries v)

def delivT : LinkTable (Role × Role) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := delivLinks
  Pre l r := PR l.1 r ∧ r.bgp.isSome = true
  Post l ip o := ∃ z, o = some z ∧ PR l.2 z ∧ z.nextHop = .ip ip
  Err _ _ := False

set_option maxHeartbeats 4000000 in
link_classes delivOk : delivT unfolding [PR, DOWN, Route.asPath, Route.communities,
  Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some,
  Option.isSome_none, Option.isNone_some, Option.isNone_none]

end FatTree.Open.K20.Proof
