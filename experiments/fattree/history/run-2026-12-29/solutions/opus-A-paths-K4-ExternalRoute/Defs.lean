import experiments.fattree.runs.trial.Steps

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

/-- A route for `p` as the invariant wants it: marked external, of class `t`. -/
def Good (t : Nat) (r : Route) : Prop :=
  (communitiesOf r).contains externalTag = true ∧ OfClass t r

def isAggr (i : Fin network.size) : Prop := i.val < 8
def isCore (i : Fin network.size) : Prop := 8 ≤ i.val ∧ i.val < 12
def isEdge (i : Fin network.size) : Prop := 12 ≤ i.val

def coreAses : List Nat := [4200100000, 4200100001, 4200100002, 4200100003]
def aggrAses : List Nat := [4200000100, 4200000101, 4200001100, 4200001101, 4200002100,
  4200002101, 4200003100, 4200003101]

/-- The ASes of the routers above router `i`. -/
def upAses (i : Fin network.size) : List Nat :=
  if i.val < 8 then coreAses else if i.val < 12 then [] else coreAses ++ aggrAses

/-- The ASes of routers above `i` prepended to a path the WAN may announce. -/
def TShape (i : Fin network.size) (r : Route) : Prop :=
  ∃ F asns, r.asPath = ((F ++ 64500 :: asns).map AsSet.single).toArray ∧
    (∀ a ∈ F, a ∈ upAses i) ∧ ∀ a ∈ asns, 0 < a ∧ a < 4200000000

/-- What every route for `p` at router `i` satisfies. -/
def U (t : Nat) (i : Fin network.size) (r : Route) : Prop :=
  Good t r ∧ TShape i r ∧ r.isBgpRoute = true ∧ r.nonRouting = false ∧
  (communitiesOf r).contains Bgp.noExport = false ∧
  (communitiesOf r).contains Bgp.noAdvertise = false ∧
  (¬ isCore i → (communitiesOf r).contains downTag = true)

/-- The invariant of router `i`. -/
def InvS (p : Prefix) (t : Nat) (i : Fin network.size) (st : RouterState) : Prop :=
  AllFwd st ∧ ∀ r ∈ st.main ++ st.bgp ++ st.bgpBest, r.network = p → U t i r

/-! ## Facts about the network, by evaluation -/

theorem netFacts : network.routers.all (fun r =>
    r.bgp.isSome && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
    (r.bgp.map fun p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath).getD false &&
    r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
    r.bgpLinks.all (fun l => decide (l.sender < network.size) &&
      !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty))
    = true := by native_decide

structure RouterFacts (r : Router) : Prop where
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  ann : r.announcements = #[]
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  base : ∀ b ∈ r.base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  links : ∀ l ∈ r.bgpLinks, l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[]

theorem routerFacts (i : Fin network.size) : RouterFacts network.routers[i] := by
  have h := netFacts
  simp only [Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', Array.any_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, ha⟩, hs⟩, hg⟩, ho⟩, hi⟩, hp⟩, hbase⟩, hl⟩ := h
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp hb
  rw [hp'] at hp
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Array.isEmpty_iff,
    Bool.not_eq_true'] at hp
  refine ⟨⟨p, hp', hp.1, hp.2⟩, ha, hs, hg, ho, hi, fun b hb' => ?_,
    fun l hl' => ⟨(hl l hl').1.1, (hl l hl').1.2, (hl l hl').2⟩⟩
  have := hbase b hb'
  simpa [List.any_eq_true] using this

theorem ne_of_fabric {p q : Prefix} (hp : External p) (hq : q ∈ fabricBlocks)
    {n : Prefix} (hn : q.containsPrefix n = true) : n ≠ p := by
  rintro rfl
  rw [hp q hq] at hn
  cases hn

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial
open LeanBatfish LeanBatfish.Model

theorem nhFacts : network.routers.all (fun r =>
    r.bgpLinks.all (fun l => r.base.any (·.network == Prefix.make l.session.reverse.localIp 31)) &&
    r.externalPeers.all (fun e => r.base.any (·.network == Prefix.make e.1 31))) = true := by
  native_decide

theorem nh_link (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ∃ b ∈ network.routers[i].base, b.network = Prefix.make l.session.reverse.localIp 31 := by
  have h := nhFacts
  simp only [Array.all_eq_true', Bool.and_eq_true, Array.any_eq_true, beq_iff_eq] at h
  obtain ⟨j, hj, hb⟩ := (h _ (Array.getElem_mem (i := i.val) i.isLt)).1 l hl
  exact ⟨_, Array.getElem_mem hj, hb⟩

theorem nh_peer (i : Fin network.size) {e : Ip × Bgp.Session}
    (he : e ∈ network.routers[i].externalPeers) :
    ∃ b ∈ network.routers[i].base, b.network = Prefix.make e.1 31 := by
  have h := nhFacts
  simp only [Array.all_eq_true', Bool.and_eq_true, Array.any_eq_true, beq_iff_eq] at h
  obtain ⟨j, hj, hb⟩ := (h _ (Array.getElem_mem (i := i.val) i.isLt)).2 e he
  exact ⟨_, Array.getElem_mem hj, hb⟩

end FatTree.Paths.K4.Trial
