import experiments.fattree.runs.trial.Common

/-!
# The tables of links whose verification conditions the solver proves

A link is labeled with the classes of its sender and receiver, and a kind, which for
`edge0_0` says which of its routes the condition is about (`PreInv`).
-/

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

variable (N : Network)

/-- The configuration of router `u`. -/
def cfgOf (u : Nat) : Configuration := (N.routers[u]?.map (·.config)).getD default

/-- The class of router `u`. -/
def clsAt (u : Nat) : Nat := clsOf (cfgOf N u).hostname

/-- The BGP links of router `v`. -/
def linksAt (v : Nat) : List BgpLink := (N.routers[v]?.map (·.bgpLinks.toList)).getD []

/-- Every link of the network; the links from `edge0_0` also for its main-RIB routes. -/
def invLinks : List (LinkSpec (Nat × Nat × Nat)) :=
  (List.range N.size).flatMap fun v => (linksAt N v).flatMap fun l =>
    [{ sender := l.sender, receiver := v, session := l.session, main := false,
       label := (clsAt N l.sender, clsAt N v, 0) }] ++
    (if clsAt N l.sender = 0 then
      [{ sender := l.sender, receiver := v, session := l.session, main := true,
         label := (clsAt N l.sender, clsAt N v, 1) }] else [])

/-- The links from a router one step closer to the origin. -/
def delLinks : List (LinkSpec (Nat × Nat × Nat)) :=
  (List.range N.size).flatMap fun v => (linksAt N v).filterMap fun l =>
    if dist (clsAt N l.sender) + 1 = dist (clsAt N v) then
      some { sender := l.sender, receiver := v, session := l.session, main := false,
             label := (clsAt N l.sender, clsAt N v, 0) }
    else none

/-- The routes of the sender a link's condition is about: of `edge0_0`, by kind: its own BGP route
(0), or its connected route over a main-RIB link (1). -/
def PreInv (cw k : Nat) (r : Route) : Prop :=
  if cw = 0 then (if k = 0 then Orig r else Conn r) else Iface cw r

/-- What the receiver gets: nothing at `edge0_0`; elsewhere a route of its interface, learned from
the sender, and a shortest-path route when it comes from `edge0_0`. -/
def PostInv (cw cv : Nat) (ip : Ip) (z : Route) : Prop :=
  if cv = 0 then False else Iface cv z ∧ rfOf z = some (.ip ip) ∧ (cw = 0 → Good cv z)

/-- What a link carries stays within the receiver's interface. -/
def invTable : LinkTable (Nat × Nat × Nat) where
  net := some dst
  cfg := cfgOf N
  links := invLinks N
  Pre l r := PreInv l.1 l.2.2 r
  Post l ip o := ∀ z, o = some z → PostInv l.1 l.2.1 ip z
  Err _ _ := True

/-- A link from a router one step closer delivers a shortest-path route. -/
def delTable : LinkTable (Nat × Nat × Nat) where
  net := some dst
  cfg := cfgOf N
  links := delLinks N
  Pre l r := Good l.1 r
  Post l ip o := ∃ z, o = some z ∧ Good l.2.1 z ∧ z.nextHop = .ip ip ∧ rfOf z = some (.ip ip)
  Err _ _ := False

end FatTree.Plain.Trial
