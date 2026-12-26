import experiments.fattree.runs.trial.Defs

/-!
# The links of the fat tree, with their labels
-/

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- Tier, pod and index of a router, from its hostname: `edge<p>_<x>`, `aggr<p>_<i>`, `core<c>`
(as tier 2, pod 0, index `c`). -/
def parseHost (h : String) : Nat × Nat × Nat :=
  let tier := if h.startsWith "edge" then 0 else if h.startsWith "aggr" then 1 else 2
  let rest := (h.drop 4).toString
  match rest.splitOn "_" with
  | [a, b] => (tier, a.toNat!, b.toNat!)
  | [a] => (tier, 0, a.toNat!)
  | _ => (tier, 0, 0)

def hostAt (i : Nat) : String := (network.routers[i]!).config.hostname

def sLabel (i : Nat) : SLabel :=
  match parseHost (hostAt i) with
  | (0, p, x) => (0, p, x, edgeTenantsTable[10 * p + x]!)
  | (1, p, i) => (1, p, i, [])
  | (_, _, c) => (2, c, c / 10, [])

/-- A receiver, as the table of interfaces needs it. -/
def rLabelK (i : Nat) : RLabel :=
  match parseHost (hostAt i) with
  | (0, _, _) => (0, 0, 0)
  | (1, p, _) => (1, p, 0)
  | (_, _, _) => (2, 0, 0)

/-- The label of a link in the table of interfaces: an aggregation router receives from a core
 only routes from above, whatever its pod. -/
def kLabel (u v : Nat) : KLabel :=
  let s := sLabel u
  let r := rLabelK v
  if s.1 = 2 then (s, (r.1, 0, 0)) else (s, r)

/-- A receiver, as the table of deliveries needs it. -/
def rLabelD (i : Nat) : RLabel :=
  match parseHost (hostAt i) with
  | (0, p, x) => (0, p, x)
  | (1, p, i) => (1, p, i)
  | (_, _, c) => (2, c, c / 10)

def closedOf (u v : Nat) : List Nat :=
  (((closedIn[v]!).find? fun e => e.1 == u).map (·.2)).getD []

/-- The configuration of router `i`. -/
def routerConfig (i : Nat) : Configuration := (network.routers[i]!).config

/-- All BGP links of the network, seen from their receivers. -/
def allLinks : List (Nat × BgpLink) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.map fun l => (r.index, l)

def keepTable : LinkTable KLabel where
  net := none
  cfg := routerConfig
  links := allLinks.map fun (v, l) =>
    { sender := l.sender, receiver := v, session := l.session, label := kLabel l.sender v }
  Pre := KPre
  Post := KPost
  Err := fun _ _ => True

def deliverTable : LinkTable DLabel where
  net := none
  cfg := routerConfig
  links := (allLinks.filter fun (v, l) =>
      (sLabel l.sender).1 != 0 || ((sLabel l.sender).2.2.2.all fun t => !(closedOf l.sender v).contains t)).map
    fun (v, l) =>
    { sender := l.sender, receiver := v, session := l.session,
      label := ((sLabel l.sender, rLabelD v), closedOf l.sender v) }
  Pre := DPre
  Post := DPost
  Err := fun _ _ => False

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol
open LeanBatfish.Staged

/-- The links of a table into the routers of indices `[32 k, 32 k + 32)`. -/
def chunk {κ : Type} (t : LinkTable κ) (k : Nat) : LinkTable κ :=
  { t with links := t.links.filter fun l => l.receiver / 32 == k }

def keepChunk (k : Nat) : LinkTable KLabel := chunk keepTable k
def deliverChunk (k : Nat) : LinkTable DLabel := chunk deliverTable k

end FatTree.Tenants.K20.Sol
