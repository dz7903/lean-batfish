import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the fat tree, by computation

The block of the destination (`blk`), the routes each router may hold for it (`U`, a fixpoint
of origination, export and import), and the checks the CB-graph of `Solution` uses, each
decided by `native_decide`.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addU (acc : Array Route) (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => if blk y.network && !acc.contains y then acc.push y else acc
  | _ => acc

/-- One round: add what each router may originate or import for the destination. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => Id.run do
    let mut acc := U.getD r.index #[]
    match r.bgp with
    | none => pure ()
    | some p =>
      for (name, mech) in bgpOrigination r.config p do
        match name.bind r.config.routingPolicies.find? with
        | some pol => for x in U.getD r.index #[] do acc := addU acc (Bgp.redistribute r.config p pol mech x)
        | none => pure ()
    for l in r.bgpLinks do
      match N.routers[l.sender]? with
      | some k =>
        for x in U.getD l.sender #[] do
          if blk x.network then
          let s := l.session.reverse
          match Bgp.exportRoute k.config s x with
          | .ok (some y) => acc := addU acc (Bgp.importRoute r.config l.session y)
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config s x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
            | .ok (some y) => acc := addU acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
      | none => pure ()
    return acc

def U0 (N : Network) : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => U0 N
  | n + 1 => stepU N (iterU N n)

/-- The routes router `k` may hold for the destination. Only `blockRouterCheck` below makes
this a fact. -/
def U (k : Nat) : Array Route := (iterU network 6).getD k #[]

/-! ## Valley-free routes -/

def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => utdB l
  | none => false

theorem upThenDown_of_utdB {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of_vfB {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    FatTree.ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, upThenDown_of_utdB h⟩
  · cases h

/-! ## Checks -/

/-- A route that may be a selected BGP route: not a routing route of distance below eBGP's. -/
def candOK (x : Route) : Bool := x.nonRouting || decide (20 ≤ x.admin)

/-- Over link `l` from `u` (router `k`) to router `r`, every route `u` may select for the
destination is sent and accepted, with the next hop at the other end of the link. -/
def linkOk (u : Nat) (k r : Router) (l : BgpLink) : Bool :=
  l.sender == u && !l.session.reverse.additionalPaths &&
  (U u).all fun x => !blk x.network || !candOK x ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => match Bgp.importRoute r.config l.session e with
      | .ok (some z) => z.nextHop == .ip l.session.remoteIp
      | _ => false
    | _ => false

/-- The CB-edge from `u` to `v`. -/
def edgeChk (u v : Fin network.size) : Bool :=
  u != v && network.routers[v].base.all (outsideB blk ·.network) &&
  (U v).all (fun y => !blk y.network || !y.nonRouting) &&
  (match network.routers[v].bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  network.routers[v].bgpLinks.any (linkOk u network.routers[u] network.routers[v])

/-- The CB-root of the origin: it redistributes a connected route for the destination, and
every route it may select for it is its own. -/
def origChk (i : Fin network.size) : Bool :=
  (match network.routers[i].bgp with
    | some p => (bgpOrigination network.routers[i].config p).any fun (name, mech) =>
      match name.bind network.routers[i].config.routingPolicies.find? with
      | some pol => network.routers[i].base.any fun c => blk c.network && !c.nonRouting &&
          (match Bgp.redistribute network.routers[i].config p pol mech c with
            | .ok (some _) => true
            | _ => false)
      | none => false
    | none => false) &&
  (U i).all fun x => !blk x.network || !candOK x ||
    (network.routers[i].config.exportBgpFromBgpRib &&
      (x.bgp.map (·.receivedFrom)) == some .self)

/-- Per router: its index, BGP, distances, connected routes. -/
def routerChk (i : Fin network.size) : Bool :=
  network.routers[i].index == i.val &&
  network.routers[i].bgp.isSome &&
  fwdRouterB network.routers[i] &&
  network.blockRouterCheck blk U (fun _ _ => #[]) network.routers[i] &&
  network.routers[i].config.keepsAdmin &&
  network.routers[i].announcements.isEmpty &&
  (match network.routers[i].bgp with
    | some p => p.aggregates.isEmpty
    | none => true) &&
  network.routers[i].externalPeers.isEmpty &&
  network.routers[i].bgpLinks.all (fun l =>
    decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) &&
  network.routers[i].bgpLinks.all (fun l => network.routers[i].base.any fun c =>
    !c.nonRouting && c.network == Prefix.make l.session.remoteIp c.network.len) &&
  network.routers[i].base.all (fun c => !blk c.network || !c.nonRouting) &&
  (U i).all (fun y => !blk y.network || y.nonRouting ||
    network.routers[i].base.all fun c => !blk c.network || y == c) &&
  (U i).all (fun r => !blk r.network || vfB i r)

theorem routerChk_all : ∀ i, routerChk i = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

end FatTree.Guarded.K4.Proof
