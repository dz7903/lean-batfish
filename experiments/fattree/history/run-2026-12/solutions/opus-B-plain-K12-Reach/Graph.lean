import experiments.fattree.runs.trial.Facts

/-!
# The CB-graph of the 12-pod fat tree under `plain`, for reachability of `edge0_0`'s subnet
-/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

set_option maxRecDepth 100000

def origin : Fin network.size := ⟨originIdx, by rw [size_eq]; decide⟩

/-- Router `i`. -/
def rt (i : Fin network.size) : Router := network.routers[i]'i.isLt

theorem update_eq (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input) :
    network.system.update i Y x = (rt i).update network.routers (network.states Y) x := rfl

theorem getElem?_rt {k : Nat} (h : k < network.size) : network.routers[k]? = some (rt ⟨k, h⟩) :=
  Array.getElem?_eq_getElem h

theorem getD_rt {k : Nat} (h : k < network.size) : network.routers.getD k default = rt ⟨k, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, getElem?_rt h]

/-! ## Routes whose AS path follows distances to `edge0_0` -/

/-- A path whose `j`-th AS is a router at most `size - 1 - j` hops from `edge0_0`, in a router at
most `size` hops from it (`d`). -/
def GoodPath (d : Nat) (p : AsPath) : Prop :=
  d ≤ p.size ∧ ∀ j (h : j < p.size), ∃ a, p[j] = AsSet.single a ∧ asDist a + j + 1 ≤ p.size

/-- A route learned over eBGP, as the fabric's sessions deliver them. -/
structure Learned (y : Route) : Prop where
  protocol : y.protocol = .bgp
  bgp : y.bgp.isSome = true
  weight : (y.bgp.getD {}).weight = 0
  lp : (y.bgp.getD {}).localPreference = 100
  comms : y.communities = {}
  generated : y.generated = false
  local_ : (y.bgp.getD {}).isTrackableLocal = false

/-- The routes for the destination router `i` may hold. -/
def OK (i : Fin network.size) (y : Route) : Prop :=
  if i = origin then y = r0 ∨ y = y0 else Learned y ∧ GoodPath (dist i) y.asPath

/-- The invariant. -/
def Inv (i : Fin network.size) (x : RouterState) : Prop :=
  AllFwd x ∧ (∀ y ∈ x.bgpBest, y.network = FatTree.dst → OK i y) ∧
    (∀ y ∈ x.main, y.network = FatTree.dst → OK i y)

theorem inv_empty (i : Fin network.size) : Inv i {} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [AllFwd, Every, RouterState.routes]

theorem asDist_zero {a : Nat} (h : asDist a = 0) : a = originAs := by
  unfold asDist at h
  split at h
  · rename_i b d hf
    have hm := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    have := List.all_eq_true.mp asTable_origin _ hm
    simp only at h hb
    subst h
    simp at this hb
    rw [← hb, this]
  · cases h

theorem goodPath_cons {d du a : Nat} {P : AsPath} (hd : d ≤ du + 1) (ha : asDist a ≤ du)
    (hP : GoodPath du P) : GoodPath d (#[AsSet.single a] ++ P) := by
  obtain ⟨h1, h2⟩ := hP
  refine ⟨by simp; omega, fun j hj => ?_⟩
  simp only [Array.size_append, List.size_toArray, List.length_singleton] at hj ⊢
  rcases j with _ | j
  · exact ⟨a, by simp, by omega⟩
  · obtain ⟨b, hb, hbd⟩ := h2 j (by omega)
    refine ⟨b, ?_, by omega⟩
    rw [Array.getElem_append_right (by simp)]
    simpa using hb

theorem goodPath_last {d : Nat} {P : AsPath} (hP : GoodPath d P) (hd : 0 < d) :
    ∃ j, ∃ h : j < P.size, P[j] = AsSet.single originAs := by
  obtain ⟨h1, h2⟩ := hP
  obtain ⟨a, ha, had⟩ := h2 (P.size - 1) (by omega)
  exact ⟨P.size - 1, by omega, by rw [ha, asDist_zero (a := a) (by omega)]⟩

theorem containsAs_of {P : AsPath} {a j : Nat} {h : j < P.size} (hj : P[j] = AsSet.single a) :
    Bgp.AsPath.containsAs P a = true := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_true]
  exact ⟨j, h, by simp [hj, AsSet.single, Bgp.AsSet.contains]⟩

theorem containsAs_false {P : AsPath} {a : Nat}
    (h : ∀ j (hj : j < P.size), ∃ b, P[j] = AsSet.single b ∧ b ≠ a) :
    Bgp.AsPath.containsAs P a = false := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_false]
  intro j hj
  obtain ⟨b, hb, hba⟩ := h j hj
  simp [hb, AsSet.single, Bgp.AsSet.contains]
  exact fun e => hba e.symm


/-! ## The checks, unpacked -/

structure RouterFacts (i : Fin network.size) (r : Router) : Prop where
  index : r.index = i.val
  rib : r.config.exportBgpFromBgpRib = true
  ann : r.announcements = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧
    (Bgp.ribSettings p).localOriginationTieBreaker = .noPreference ∧
    p.independentNetworkPolicy = none
  base : ∀ c ∈ r.base, c.network = FatTree.dst → i = origin ∧ c = r0
  distLt : dist i < 1000
  distPos : i ≠ origin → 0 < dist i

theorem router_facts (i : Fin network.size) : RouterFacts i (rt i) := by
  have h := routers_of allRouters_ok i
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hrib⟩, hann⟩, hospf⟩, hisis⟩, hstat⟩, hgen⟩, hbgp⟩, hbase⟩, hlt⟩, hpos⟩ := h
  have hio : i = origin ↔ i.val = originIdx := by
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h
  refine ⟨hidx, hrib, hann, hospf, hisis, hstat, hgen, ?_, ?_, hlt, ?_⟩
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', beq_iff_eq,
        Option.isNone_iff_eq_none] at hbgp
      exact ⟨p, hp, hbgp.1.1.1, hbgp.1.1.2, hbgp.1.2, hbgp.2⟩
    · cases hbgp
  · intro c hc hcn
    split at hbase
    · rename_i hi
      have := Array.all_eq_true'.mp hbase c hc
      simp [hcn] at this
      exact ⟨hio.mpr (by simpa using hi), this⟩
    · have := Array.all_eq_true'.mp hbase c hc
      simp [hcn] at this
  · intro hne
    rcases hpos with h | h
    · exact absurd (hio.mpr (by simpa using h)) hne
    · exact h

structure LinkFacts (i : Fin network.size) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < network.size
  ne : l.sender ≠ i.val
  ebgp : l.session.isEbgp = true
  imp : l.session.localEnd.af.importPolicy = none
  sc1 : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  sc2 : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  inact : l.session.reverse.advertiseInactive = true
  addp : l.session.reverse.additionalPaths = false
  gens : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  exp : exportOk (network.routers.getD l.sender default) l.session.reverse = true
  d1 : dist i ≤ dist l.sender + 1
  d2 : asDist l.session.remoteAs ≤ dist l.sender
  d3 : asDist l.session.localAs = dist i
  conn : ∃ c ∈ r.base, c.nonRouting = false ∧
    c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩
  uniq : ∀ l2 ∈ r.bgpLinks, l2.session.remoteIp = l.session.remoteIp → l2.sender = l.sender

theorem link_facts (i : Fin network.size) (l : BgpLink) (hl : l ∈ (rt i).bgpLinks) :
    LinkFacts i (rt i) l := by
  have h := links_of allLinks_ok i l hl
  simp only [linkCheck, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq, Array.any_eq_true',
    Array.all_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hne⟩, heb⟩, himp⟩, hs1⟩, hs2⟩, hmode⟩, hin⟩, hadd⟩, hgen⟩, hexp⟩,
    hd1⟩, hd2⟩, hd3⟩, hconn⟩, huniq⟩ := h
  refine ⟨hlt, hne, heb, himp, hs1, hs2, hmode, hin, hadd, hgen, hexp, hd1, hd2, hd3, ?_, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := hconn
    exact ⟨c, hc, hc'.1, hc'.2⟩
  · intro l2 hl2 he
    rcases huniq l2 hl2 with h | h
    · exact absurd he h
    · exact h

theorem exportOk_spec {k : Router} {s : Bgp.Session} (h : exportOk k s = true) :
    ∃ name cname cp, k.config.routingPolicies.find? s.localEnd.af.exportPolicy =
      some (peerExport name cname) ∧ k.config.routingPolicies.find? cname = some cp ∧
      cp.statements = #[.static .returnTrue] := by
  unfold exportOk at h
  split at h
  · rename_i pol hpol
    split at h
    · rename_i c hc
      split at h
      · rename_i cp hcp
        exact ⟨pol.name, c, cp, by rw [hpol, ← isPeerExport_eq hc], hcp, isReturnTrue_eq h⟩
      · cases h
    · cases h
  · cases h

end FatTree.Plain.K12.Proof
