import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph's ingredients and the checks computed on the network
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The converged predicates: the main RIB resolves the router's connected prefixes (`conn`);
the router has a best route for the destination that it sends on (`has`). -/
inductive P where
  | conn
  | has
  deriving DecidableEq, Repr, Hashable

theorem size_eq : network.size = 20 := by native_decide

/-- The route `z`, imported by router `w`, has a next hop that a connected prefix of `w`
resolves. -/
def resolvesB (w : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => w.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len
  | _ => true

/-- The link `l` into router `w` carries every route of its sender for the destination that
the sender may keep as best: the sender exports it and `w` imports it, with a next hop that
resolves. -/
def edgeOkB (w : Nat) (l : BgpLink) : Bool :=
  let r := network.routers[w]!
  let k := network.routers[l.sender]!
  decide (l.sender < network.size) && l.sender != w && w != 12 &&
  k.bgp.isSome && !l.session.reverse.additionalPaths && k.config.exportBgpFromBgpRib &&
  (U l.sender).all fun u => !block u.network || (!u.nonRouting && decide (u.admin < 20)) ||
    match Bgp.exportRoute k.config l.session.reverse u with
    | .ok (some y) => match Bgp.importRoute r.config l.session y with
      | .ok (some z) => resolvesB r z
      | _ => false
    | _ => false

def e00 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

def roots : List (Root network.size P) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e00, own := [.conn], concl := .has }]

def edges : List (Edge network.size P) :=
  (List.finRange network.size).flatMap fun w =>
    network.routers[w].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size ∧ edgeOkB w.val l = true then
        some { src := ⟨l.sender, h.1⟩, prem := .has, dst := w, own := [.conn], concl := .has }
      else none

def targets : List (Fin network.size × P) :=
  (List.finRange network.size).filterMap fun i =>
    if tier (hostOf network i) = some 0 then some (i, .has) else none

def cert (f : Fin network.size × P) : List Chain := findChains roots edges 2 f.1 f.2

theorem chains_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  native_decide

/-! ## Checks on the routers -/

def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · exact ⟨_, ‹_›, h⟩
    · cases h

theorem check_step : network.stepCheck = true := by native_decide

theorem check_index : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem check_block : ∀ i : Fin network.size,
    network.blockRouterCheck block U menu network.routers[i] = true := by native_decide

theorem check_fwd : ∀ i : Fin network.size, fwdRouterB network.routers[i] = true := by
  native_decide

theorem check_wan : ∀ i : Fin network.size, wanRejectsB network.routers[i] FatTree.dst = true := by
  native_decide

theorem check_bgp : ∀ i : Fin network.size, ∃ p, network.routers[i].bgp = some p ∧
    (Bgp.ribSettings p).multipath = false := by
  intro i
  have h : ∀ i : Fin network.size, (match network.routers[i].bgp with
      | some p => !(Bgp.ribSettings p).multipath
      | none => false) = true := by native_decide
  have := h i
  split at this
  · exact ⟨_, ‹_›, by simpa using this⟩
  · cases this

theorem check_base : ∀ i : Fin network.size, i.val ≠ 12 →
    network.routers[i].base.all (outsideB block ·.network) = true := by native_decide

theorem check_U : ∀ i : Fin network.size, i.val ≠ 12 → ∀ u ∈ U i.val, block u.network = true →
    u.nonRouting = false ∧ 20 ≤ u.admin := by
  have h : ∀ i : Fin network.size, i.val ≠ 12 → (U i.val).all (fun u => !block u.network ||
      (!u.nonRouting && decide (20 ≤ u.admin))) = true := by native_decide
  intro i hi u hu hb
  have := Array.all_eq_true'.mp (h i hi) u hu
  simpa [hb] using this

theorem check_U12_self : ∀ u ∈ U 12, block u.network = true → (u.nonRouting = false → 20 ≤ u.admin) →
    u.bgp.map (·.receivedFrom) = some .self := by
  have h : (U 12).all (fun u => !block u.network || (!u.nonRouting && decide (u.admin < 20)) ||
      u.bgp.map (·.receivedFrom) == some .self) = true := by native_decide
  intro u hu hb ha
  have := Array.all_eq_true'.mp h u hu
  simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at this
  rcases this with ⟨h1, h2⟩ | h
  · have := ha h1; omega
  · exact h

/-- What `edge0_0` originates for the destination from a route of its main RIB. -/
def originB (r : Router) (u : Route) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech u with
        | .ok (some _) => true
        | _ => false
      | none => false
  | none => false

theorem check_U12_origin : ∀ u ∈ U 12, block u.network = true → u.nonRouting = false →
    originB network.routers[e00] u = true := by
  have h : (U 12).all (fun u => !block u.network || u.nonRouting ||
      originB network.routers[e00] u) = true := by native_decide
  intro u hu hb hn
  have := Array.all_eq_true'.mp h u hu
  simpa [hb, hn] using this

theorem check_base12 : ∃ c ∈ network.routers[e00].base, block c.network = true ∧
    c.nonRouting = false := by
  have h : network.routers[e00].base.any (fun c => block c.network && !c.nonRouting) = true := by
    native_decide
  obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp h
  exact ⟨c, hc, by simpa using h⟩

theorem check_admin12 : network.routers[e00].config.keepsAdmin = true ∧
    network.routers[e00].announcements = #[] ∧
    (∀ p, network.routers[e00].bgp = some p → p.aggregates = #[]) ∧
    network.routers[e00].externalPeers = #[] ∧
    ∀ l ∈ network.routers[e00].bgpLinks,
      20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) := by
  have h1 : network.routers[e00].config.keepsAdmin = true := by native_decide
  have h2 : network.routers[e00].announcements.isEmpty = true := by native_decide
  have h3 : (match network.routers[e00].bgp with
    | some p => p.aggregates.isEmpty
    | none => true) = true := by native_decide
  have h4 : network.routers[e00].externalPeers.isEmpty = true := by native_decide
  have h5 : network.routers[e00].bgpLinks.all (fun l =>
      decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) = true := by
    native_decide
  refine ⟨h1, by simpa using h2, fun p hp => ?_, by simpa using h4, fun l hl => ?_⟩
  · rw [hp] at h3; simpa using h3
  · simpa using Array.all_eq_true'.mp h5 l hl

theorem check_origin : ∀ i : Fin network.size, ∀ u ∈ U i.val, block u.network = true →
    fromOriginB u = true := by
  have h : ∀ i : Fin network.size, (U i.val).all (fun u => !block u.network || fromOriginB u) = true := by
    native_decide
  intro i u hu hb
  have := Array.all_eq_true'.mp (h i) u hu
  simpa [hb] using this

theorem check_link : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks, l.sender ≠ i.val := by
  have h : ∀ i : Fin network.size, network.routers[i].bgpLinks.all (fun l => l.sender != i.val) = true := by
    native_decide
  intro i l hl
  simpa using Array.all_eq_true'.mp (h i) l hl

end FatTree.Open.K4.Sol
