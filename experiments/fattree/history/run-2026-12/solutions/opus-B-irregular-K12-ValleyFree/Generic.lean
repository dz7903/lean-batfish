import LeanBatfishLib
import experiments.fattree.spec.Properties.ValleyFree

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

theorem findIdx?_spec {α : Type} {p : α → Bool} {xs : Array α} {i : Nat}
    (h : xs.findIdx? p = some i) : ∃ hi : i < xs.size, p xs[i] = true := by
  rw [Array.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hi, h1, _⟩ := h
  exact ⟨hi, h1⟩

theorem step_has (acc : Array Route) (a : Route) (q : Route → Bool) (c : Nat → Bool)
    (hq : ∀ i (hi : i < acc.size), q acc[i] = true → acc[i].network = a.network) :
    (∃ y ∈ (match acc.findIdx? q with
      | none => acc.push a
      | some i => if c i then acc.set! i a else acc), y.network = a.network) ∧
    ∀ y ∈ acc, ∃ y' ∈ (match acc.findIdx? q with
      | none => acc.push a
      | some i => if c i then acc.set! i a else acc), y'.network = y.network := by
  split
  · exact ⟨⟨a, by simp, rfl⟩, fun y hy => ⟨y, Array.mem_push.mpr (Or.inl hy), rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hqi⟩ := findIdx?_spec hi
    have hnet := hq i hlt hqi
    split
    · simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]
      refine ⟨⟨a, Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, rfl⟩, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
      by_cases hji : j = i
      · subst hji; exact ⟨a, Array.mem_iff_getElem.mpr ⟨j, by simpa using hlt, by simp⟩, hnet.symm⟩
      · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
          by simp [Array.getElem_set, Ne.symm hji]⟩, rfl⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hnet⟩, fun y hy => ⟨y, hy, rfl⟩⟩

/-- `localBest` keeps a route for every network it is given. -/
theorem localBest_has (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx' : x ∈ rs.toList := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx'
  suffices ∀ (l : List Route) (acc : Array Route) (z : Route),
      (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = z.network from this l #[] x (Or.inl hx')
  intro l
  induction l with
  | nil =>
    intro acc z h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc z h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨k1, k2⟩ := step_has acc a (fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned ==
              (a.bgp.map (·.originMechanism)).getD .learned)
      (fun i => localBest.less p ((a.bgp.map (·.originMechanism)).getD .learned) a acc[i]!)
      (fun i hi h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
    rcases h with h | ⟨y, hy, hyz⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr k1
      · exact Or.inl h
    · obtain ⟨y', hy', hyy⟩ := k2 y hy
      exact Or.inr ⟨y', hy', hyy.trans hyz⟩


/-- A route with the best possible preference is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  apply mem_dedup_of_mem
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩
  simp only [Array.all_eq_true']
  intro r' _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-! ## The block, the invariant and the converged predicates -/

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == dst

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The list climbs, then descends. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem utd_of_utdB {l : List Nat} (h : utdB l = true) : UpThenDown l := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

def vfB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => utdB l
  | none => false

theorem vf_of_vfB {N : Network} {i : Fin N.size} {r : Route} (h : vfB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, utd_of_utdB h⟩
  · cases h

/-- A best path the router sends on. -/
def keepB (c : Configuration) (x : RouterState) (r : Route) : Bool :=
  (c.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive r

section
variable (N : Network) (U Rr : Nat → Array Route) (e00 : Fin N.size)

def Inv (v : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U v) x ∧ AllFwd x ∧ ∃ rs, x.main = mainRib rs

/-- The router resolves the next hops of what it imports, and its main RIB has its connected
route for the destination, if any. -/
def QF (v : Fin N.size) (x : RouterState) : Prop :=
  (∀ z ∈ Rr v, resolvedIn (Rib.ofRoutes x.main) z = true) ∧
    ∀ c ∈ N.routers[v].base, c.network = dst → c ∈ x.main

/-- The router selects a BGP route for the destination, which it sends on. -/
def QT (v : Fin N.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = dst ∧ r.isBgpRoute = true ∧
    keepB N.routers[v].config x r = true

def Q (v : Fin N.size) (b : Bool) (x : RouterState) : Prop :=
  if b then QT N v x else QF N Rr v x

/-- What the CB-edge over link `l` into `v` from `u` needs. -/
def EdgeSpec (u v : Fin N.size) : Prop :=
  v ≠ e00 ∧ u ≠ v ∧ ∃ l ∈ N.routers[v].bgpLinks, l.sender = u.val ∧
    N.routers[v].bgp.isSome ∧ N.routers[u].bgp.isSome ∧
    l.session.reverse.additionalPaths = false ∧
    ∀ x ∈ U u, x.network = dst → x.isBgpRoute = true → ∃ ex z,
      Bgp.exportRoute N.routers[u].config l.session.reverse x = .ok (some ex) ∧
      Bgp.importRoute N.routers[v].config l.session ex = .ok (some z) ∧ z ∈ Rr v

def rootsL : List (IndexedCBGraph.Root N.size Bool) :=
  { router := e00, own := [false], concl := true } ::
    (List.finRange N.size).map fun v => { router := v, concl := false }

structure Hyps (E : List (IndexedCBGraph.Edge N.size Bool)) : Prop where
  idx : ∀ i : Fin N.size, N.routers[i].index = i.val
  step : N.stepCheck = true
  block : ∀ i : Fin N.size, N.blockRouterCheck blk U menu N.routers[i] = true
  fwd : ∀ i : Fin N.size, fwdRouterB N.routers[i] = true
  conn : ∀ v : Fin N.size, ∀ z ∈ Rr v, ∀ nh, z.nextHop = .ip nh →
    ∃ len : Fin 33, ∃ c ∈ N.routers[v].base, c.nonRouting = false ∧ c.network = Prefix.make nh len
  base : ∀ v : Fin N.size, ∀ c ∈ N.routers[v].base, c.network = dst →
    v = e00 ∧ c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0
  uBgp : ∀ v : Fin N.size, v ≠ e00 → ∀ r ∈ U v, r.network = dst →
    r.isBgpRoute = true ∧ r.nonRouting = false
  mp : ∀ v : Fin N.size, ∀ p, N.routers[v].bgp = some p → (Bgp.ribSettings p).multipath = false
  ePol : ∃ p, N.routers[e00].bgp = some p ∧ p.aggregates = #[] ∧ ∃ name mech pol c y,
    (name, mech) ∈ bgpOrigination N.routers[e00].config p ∧
    name.bind N.routers[e00].config.routingPolicies.find? = some pol ∧
    c ∈ N.routers[e00].base ∧ c.network = dst ∧
    Bgp.redistribute N.routers[e00].config p pol mech c = .ok (some y)
  eAnn : N.routers[e00].announcements = #[]
  eExp : N.routers[e00].config.exportBgpFromBgpRib = true
  eU : ∀ x ∈ U e00, x.network = dst → (x.nonRouting = true ∨ x.isBgpRoute = true) →
    x.isBgpRoute = true ∧ x.bgp.map (·.receivedFrom) = some .self
  eRecv : ∀ l ∈ N.routers[e00].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    inU blk (U l.sender) (sendFitsB blk ((U e00).filter (·.isBgpRoute)) k l.session.reverse
      N.routers[e00].config l.session) = true
  edges : ∀ e ∈ E, e.prem = true ∧ e.concl = true ∧ e.own = [false] ∧ EdgeSpec N U Rr e00 e.src e.dst
  vf : ∀ i : Fin N.size, ∀ r ∈ U i, r.network = dst → FatTree.ValleyFree N i r

end

end FatTree.Irregular.K12.Sol
