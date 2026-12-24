import experiments.fattree.runs.trial.Safety

/-!
# Computed checks for the liveness argument
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- The next hop of `z` resolves through a connected route of router `ri`, which its main RIB
always keeps once it has updated. -/
def resolvesB (ri : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || ri.base.any fun c =>
      c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
      (List.range 33).any fun len => if h : len < 33 then decide (c.network = Prefix.make nh ⟨len, h⟩) else false
  | _ => true

/-- Router `i` (not `edge0_0`) learns a route for the destination over link `l` from any BGP
route for it its sender may hold. -/
def hopB (i : Nat) (l : BgpLink) : Bool :=
  match network.routers[i]?, network.routers[l.sender]? with
  | some ri, some k =>
    decide (l.sender < network.size) && i != 12 &&
    ri.base.all (outsideB blk ·.network) && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun m => !blk m.network || !m.isBgpRoute ||
      match Bgp.exportRoute k.config l.session.reverse m with
      | .ok (some e) => match Bgp.importRoute ri.config l.session e with
        | .ok (some z) => resolvesB ri z
        | _ => false
      | _ => false
  | _, _ => false

/-- Facts about every router. -/
def routerB (i : Nat) : Bool :=
  match network.routers[i]? with
  | some r =>
    r.config.exportBgpFromBgpRib &&
    (match r.bgp with
      | some p => !(Bgp.ribSettings p).multipath
      | none => false) &&
    (U i).all fun m => !blk m.network ||
      (if i == 12 then !m.nonRouting || (m.isBgpRoute && (m.bgp.map (·.receivedFrom)) == some .self)
       else m.isBgpRoute && !m.nonRouting)
  | none => false

def routersB : Bool := (List.range network.size).all routerB

/-- `edge0_0` imports nothing for the destination from its neighbors. -/
def originNoImportB : Bool :=
  match network.routers[12]? with
  | some r =>
    r.announcements.isEmpty && r.externalPeers.isEmpty &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
    r.bgpLinks.all fun l => match network.routers[l.sender]? with
      | some k => !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
        (U l.sender).all fun m => !blk m.network ||
          ((match Bgp.exportRoute k.config l.session.reverse m with
            | .ok (some e) => noRoute (Bgp.importRoute r.config l.session e)
            | _ => true) &&
          (m.isBgpRoute || match Bgp.exportMainRibRoute k.config l.session.reverse m (attrP k) with
            | .ok (some e) => noRoute (Bgp.importRoute r.config l.session e)
            | _ => true))
      | none => false
  | none => false

/-- `edge0_0` originates a route for the destination from a connected route. -/
def originB : Bool :=
  match network.routers[12]? with
  | some r => match r.bgp with
    | some p => r.base.any fun c =>
        c.admin == 0 && c.metric == 0 && !c.nonRouting &&
        (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some y) => blk y.network
            | _ => false
          | none => false
    | none => false
  | none => false

/-- The routers that eventually select a route for the destination when the links `F` fail:
`edge0_0`, then routers that learn it over working links from them. -/
def goodList (F : List (Fin network.size × Fin network.size)) : Nat → List Nat
  | 0 => [12]
  | n + 1 =>
    let S := goodList F n
    S ++ (List.range network.size).filter fun i =>
      match network.routers[i]? with
      | some r => r.bgpLinks.any fun l =>
          S.contains l.sender && hopB i l &&
          (if h : l.sender < network.size ∧ i < network.size then
            !(FatTree.bothWays network F).contains (⟨l.sender, h.1⟩, ⟨i, h.2⟩) else false)
      | none => false

def edgesOk (F : List (Fin network.size × Fin network.size)) : Bool :=
  let S := goodList F 4
  (List.range network.size).all fun i =>
    if h : i < network.size then
      FatTree.tier (FatTree.hostOf network ⟨i, h⟩) != some 0 || S.contains i
    else true

def linkB (a b : Fin network.size) : Bool := network.routers[a].bgpLinks.any (·.sender == b.val)

def failuresOk : Bool :=
  edgesOk [] &&
  (List.range network.size).all fun a => (List.range network.size).all fun b =>
    if h : a < network.size ∧ b < network.size then
      !linkB ⟨a, h.1⟩ ⟨b, h.2⟩ || edgesOk [(⟨a, h.1⟩, ⟨b, h.2⟩)]
    else true

def selfLinkB : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then !linkB ⟨i, h⟩ ⟨i, h⟩ else true

theorem routersB_ok : routersB = true := by native_decide
theorem originNoImportB_ok : originNoImportB = true := by native_decide
theorem originB_ok : originB = true := by native_decide
theorem failuresOk_ok : failuresOk = true := by native_decide
theorem selfLinkB_ok : selfLinkB = true := by native_decide

end FatTree.Irregular.K4.Trial
