import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Reject
import experiments.fattree.runs.trial.Live

/-!
# What the fat tree (4 pods, policy `open`) can hold for the destination, computed

* `U i`: the routes for the destination router `i` may hold: the closure of its base routes,
  its redistributions and what its neighbors send of theirs.
* `goodPairs`: the links `(j, i)` over which everything `j` may select for the destination
  reaches `i` (`linkOkB`).
* `reach gp bad n`: the routers reached from `edge0_0` in `n` rounds over the links of `gp`
  that are not in `bad`.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model FatTree FatTreeTrial

/-- The routes of an optional result. -/
def optArr : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- `a` with the routes of `b` it does not have. -/
def addAll (a b : Array Route) : Array Route :=
  b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

/-- The attribute policies of generated routes, as `sendFitsB` uses them. -/
def genAttr (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the closure. -/
def stepU (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r =>
    let cur := U.getD r.index #[]
    let base := r.base.filter (blk ·.network)
    let orig := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.flatMap fun x =>
              if blk x.network then optArr (Bgp.redistribute r.config p pol mech x) else #[]
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l =>
      let k := network.routers.getD l.sender default
      let s := l.session.reverse
      (U.getD l.sender #[]).flatMap fun x => if !blk x.network then #[] else
        let e1 := (optArr (Bgp.exportRoute k.config s x)).flatMap fun y =>
          optArr (Bgp.importRoute r.config l.session y)
        let e2 := if x.isBgpRoute then #[] else
          (optArr (Bgp.exportMainRibRoute k.config s x (genAttr k))).flatMap fun y =>
            optArr (Bgp.importRoute r.config l.session y)
        e1 ++ e2
    addAll cur (base ++ orig ++ recv)

def iterU : Nat → Array (Array Route)
  | 0 => network.routers.map fun _ => #[]
  | n + 1 => stepU (iterU n)

/-- The closure, reached after 6 rounds. -/
def Ufix : Array (Array Route) := iterU 6

/-- The routes for the destination router `i` may hold. -/
def U (i : Nat) : Array Route := Ufix.getD i #[]

/-- The links `(j, i)` over which a route for the destination selected by `j` reaches `i`. -/
def goodPairs : List (Nat × Nat) :=
  network.routers.toList.flatMap fun r =>
    (r.bgpLinks.toList.filter fun l => linkOkB network.routers r l (U l.sender)).map
      fun l => (l.sender, r.index)

/-- The routers reached from `edge0_0` (router 12) in `n` rounds. -/
def reach (gp bad : List (Nat × Nat)) : Nat → List Nat
  | 0 => [12]
  | n + 1 =>
    let S := reach gp bad n
    S ++ gp.filterMap fun (j, i) => if S.contains j && !bad.contains (j, i) then some i else none

theorem reach_sound (gp bad : List (Nat × Nat)) (E : Nat → Prop) (h0 : E 12)
    (hstep : ∀ j i, (j, i) ∈ gp → (j, i) ∉ bad → E j → E i) :
    ∀ n, ∀ i ∈ reach gp bad n, E i := by
  intro n
  induction n with
  | zero => intro i hi; simp [reach] at hi; subst hi; exact h0
  | succ n ih =>
    intro i hi
    simp only [reach, List.mem_append, List.mem_filterMap] at hi
    rcases hi with hi | ⟨⟨j, i'⟩, hp, hsome⟩
    · exact ih i hi
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, Option.ite_none_right_eq_some,
        Option.some.injEq] at hsome
      obtain ⟨⟨hj, hbad⟩, rfl⟩ := hsome
      refine hstep j i' hp ?_ (ih j hj)
      intro hm
      have : (bad.contains (j, i')) = true := List.contains_iff_mem.mpr hm
      rw [this] at hbad; cases hbad

/-! ## Checks -/

/-- An import from a peer outside the network rejects the fabric's prefixes. -/
def extOkB (c : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy with
  | some pn => match c.routingPolicies.find? pn with
    | some pol => firstRejects pol "INTERNAL" &&
      (match c.routeFilterLists.find? "INTERNAL" with
        | some l => l.permits dst
        | none => false)
    | none => false
  | none => false

/-- `FromOrigin`, computed. -/
def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- The edge routers are reached whatever the failed link. -/
def edgesReached (bad : List (Nat × Nat)) : Bool :=
  let S := reach goodPairs bad 6
  (List.finRange network.size).all fun i => !(tier (hostOf network i) == some 0) || S.contains i.val

def allChecks : Bool :=
  network.stepCheck &&
  network.routers.all (network.blockRouterCheck blk U (fun _ _ => #[])) &&
  (List.finRange network.size).all (fun i => network.routers[i].index == i.val) &&
  network.routers.all (fun r => r.externalPeers.all fun e => extOkB r.config e.2) &&
  network.routers.all (fun r => (U r.index).all fun x => !blk x.network || fromOriginB x) &&
  network.routers.all (fun r => r.bgpLinks.all fun l => l.sender != r.index && l.sender < network.size) &&
  network.routers.all noDstOrigB &&
  origOkB (network.routers.getD 12 default) && decide (12 < network.size) &&
  edgesReached [] &&
  (List.range network.size).all fun a => (List.range network.size).all fun b =>
    edgesReached [(a, b), (b, a)]



theorem allChecks_ok : allChecks = true := by native_decide

end FatTree.Open.K4
