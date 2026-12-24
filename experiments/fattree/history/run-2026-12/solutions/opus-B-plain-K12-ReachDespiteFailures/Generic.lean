import experiments.fattree.runs.trial.Cands
import experiments.fattree.spec.Spec

/-!
# The invariant and the verification conditions, for any network with the fat tree's facts

`Facts` lists what the proof needs of the network (checked by computation on the fat tree in
`Checks.lean`): a router `o` originating the destination, hop distances `D` from it, the hop
distance `asD a` of the router of AS `a`, and facts about each router and BGP session.
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- A route for the destination whose AS path is a walk down to the origin: segment `i` is one
AS, of a router at most `|path| - i - 1` hops from the origin, and the router holding it is at
most `|path|` hops from the origin. -/
def PathOk (asD : Nat → Nat) (dw : Nat) (x : Route) : Prop :=
  x.bgp.isSome = true ∧ x.generated = false ∧
  x.communities.contains Bgp.noAdvertise = false ∧ x.communities.contains Bgp.noExport = false ∧
  dw ≤ x.asPath.size ∧
  ∀ i (h : i < x.asPath.size), ∃ a, x.asPath[i] = AsSet.single a ∧ asD a + i + 1 ≤ x.asPath.size

theorem getElem_cons_zero {a : AsSet} {P : AsPath} (h : 0 < (#[a] ++ P).size) :
    (#[a] ++ P)[0] = a := by
  simp [Array.getElem_append]

theorem getElem_cons_succ {a : AsSet} {P : AsPath} {j : Nat} (h : j + 1 < (#[a] ++ P).size) :
    (#[a] ++ P)[j + 1] = P[j]'(by simp at h; omega) := by
  simp [Array.getElem_append]

theorem pathOk_recv {asD : Nat → Nat} {s : Bgp.Session} {x z : Route} {dk dv : Nat}
    (hr : Recv s x z) (hx : PathOk asD dk x) (hrem : asD s.remoteAs = dk) (htri : dv ≤ dk + 1) :
    PathOk asD dv z := by
  obtain ⟨_, hg, _, _, hd, hseg⟩ := hx
  have hsize : z.asPath.size = x.asPath.size + 1 := by rw [hr.asPath]; simp; omega
  refine ⟨hr.bgp, by rw [hr.generated, hg], hr.comms _, hr.comms _, by omega, ?_⟩
  intro i hi
  rw [hsize]
  have hz := hr.asPath
  cases i with
  | zero =>
    refine ⟨s.remoteAs, ?_, by omega⟩
    simp only [hz]
    exact getElem_cons_zero _
  | succ j =>
    obtain ⟨a, ha, hab⟩ := hseg j (by omega)
    refine ⟨a, ?_, by omega⟩
    simp only [hz]
    rw [getElem_cons_succ]
    exact ha

theorem containsAs_iff {P : AsPath} {b : Nat} :
    Bgp.AsPath.containsAs P b = true ↔ ∃ i, ∃ h : i < P.size, b ∈ P[i].asns := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true, Array.contains_iff_mem]

/-- An AS on the path of a received route is the sender's or is closer to the origin. -/
theorem contains_bound {asD : Nat → Nat} {dk : Nat} {x : Route} (hx : PathOk asD dk x)
    {rem b : Nat} (h : Bgp.AsPath.containsAs (#[AsSet.single rem] ++ x.asPath) b = true) :
    b = rem ∨ asD b + 1 ≤ x.asPath.size := by
  obtain ⟨i, hi, hb⟩ := containsAs_iff.mp h
  cases i with
  | zero =>
    left
    rw [getElem_cons_zero] at hb
    simpa [AsSet.single] using hb
  | succ j =>
    right
    rw [getElem_cons_succ] at hb
    obtain ⟨a, ha, hab⟩ := hx.2.2.2.2.2 j (by simp at hi; omega)
    rw [ha] at hb
    have : b = a := by simpa [AsSet.single] using hb
    subst this
    omega

/-- A nonempty path ends at an AS at distance 0. -/
theorem contains_zero {asD : Nat → Nat} {dk : Nat} {x : Route} (hx : PathOk asD dk x)
    (hne : 1 ≤ x.asPath.size) (rem : Nat) :
    ∃ a, asD a = 0 ∧ Bgp.AsPath.containsAs (#[AsSet.single rem] ++ x.asPath) a = true := by
  obtain ⟨a, ha, hab⟩ := hx.2.2.2.2.2 (x.asPath.size - 1) (by omega)
  refine ⟨a, by omega, containsAs_iff.mpr ⟨x.asPath.size - 1 + 1, by simp; omega, ?_⟩⟩
  rw [getElem_cons_succ, ha]
  simp [AsSet.single]

/-- The length best-path selection compares. -/
theorem length_eq {asD : Nat → Nat} {d : Nat} {z : Route} (hz : PathOk asD d z) :
    (z.bgp.getD {}).asPath.length = z.asPath.size := by
  obtain ⟨hb, _, _, _, _, hseg⟩ := hz
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
  have hp : (z.bgp.getD {}).asPath = z.asPath := by simp [Route.asPath, hb']
  rw [hp]
  unfold AsPath.length
  congr 1
  apply Array.filter_eq_self.mpr
  intro seg hseg'
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hseg'
  obtain ⟨a, ha, _⟩ := hseg i hi
  rw [ha]; rfl

/-! ## The facts about the network -/

section
variable (N : Network) (o : Nat) (D asD : Nat → Nat)

/-- What the proof needs of the BGP session `l` on which router `v` receives. -/
structure LinkFacts (v : Nat) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ v
  send : ∀ k, N.routers[l.sender]? = some k → SendOk k l.session.reverse ∧
    k.config.exportBgpFromBgpRib = true ∧ k.bgp.isSome = true
  ebgp : l.session.isEbgp = true
  addPath : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  importPol : l.session.localEnd.af.importPolicy = none
  asLocal : asD l.session.localAs = D v
  asRemote : asD l.session.remoteAs = D l.sender
  tri : D v ≤ D l.sender + 1

/-- What the proof needs of router `r`, at index `v`. -/
structure RouterFacts (v : Nat) (r : Router) : Prop where
  index : r.index = v
  fwd : fwdRouterB r = true
  bgp : r.bgp.isSome = true
  proc : ∀ p, r.bgp = some p → p.multipathEbgp = false ∧ p.multipathIbgp = false ∧
    p.aggregates = #[]
  orig : ∀ p, r.bgp = some p → ∀ y ∈ r.base, y.network = dst → ∀ nm ∈ bgpOrigination r.config p,
    ∀ pol, nm.1.bind r.config.routingPolicies.find? = some pol → ∀ z,
      Bgp.redistribute r.config p pol nm.2 y = .ok (some z) → PathOk asD 0 z ∧ z.asPath.size = 0
  origEx : v = o → ∀ p, r.bgp = some p → ∀ y ∈ r.base, y.network = dst →
    ∃ nm ∈ bgpOrigination r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
      ∃ z, Bgp.redistribute r.config p pol nm.2 y = .ok (some z)
  ann : r.announcements = #[]
  cstat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  baseDst : ∀ y ∈ r.base, y.network = dst → v = o ∧ y.isBgpRoute = false ∧ y.nonRouting = false
  hasDst : v = o → ∃ y ∈ r.base, y.network = dst
  links : ∀ l ∈ r.bgpLinks, LinkFacts N D asD v l
  res : ∀ l ∈ r.bgpLinks, ∃ y ∈ r.base, y.nonRouting = false ∧
    y.network = Prefix.make l.session.remoteIp y.network.len
  inj : ∀ l ∈ r.bgpLinks, ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp →
    l'.sender = l.sender
  dpos : v ≠ o → 1 ≤ D v
  atO : v = o → D v = 0 ∧ ∀ l ∈ r.bgpLinks, ∀ a, asD a = 0 → a = l.session.localAs

/-- What the proof needs of the network. -/
structure Facts : Prop where
  step : N.stepCheck = true
  routers : ∀ v r, N.routers[v]? = some r → RouterFacts N o D asD v r

/-- The invariant of router `v` (by index). -/
def InvN (v : Nat) (s : RouterState) : Prop :=
  AllFwd s ∧ (∀ x ∈ s.bgpBest, x.network = dst → PathOk asD (D v) x) ∧
  (∀ y ∈ s.main, y.network = dst → y.isBgpRoute = false → ∀ r, N.routers[v]? = some r → y ∈ r.base)

end

theorem invN_empty {N : Network} {D asD : Nat → Nat} (v : Nat) : InvN N D asD v {} := by
  refine ⟨?_, by simp, by simp⟩
  intro y hy
  simp [RouterState.routes] at hy

section
variable {N : Network} {o : Nat} {D asD : Nat → Nat}

/-- The destination candidates of an update: originated by `o` from its base route, or received
from a neighbor's best path. -/
theorem cand_dst (hF : Facts N o D asD) {v : Nat} {r : Router} (hr : N.routers[v]? = some r)
    {p : BgpProcess} (hp : r.bgp = some p) {X : Nat → RouterState}
    (hX : ∀ k, InvN N D asD k (X k)) {oldMain : Rib} {cands : Array Route}
    (hc : r.bgpCandidates N.routers p X (X v) oldMain #[] = .ok cands) {x : Route}
    (hx : x ∈ cands) (hxd : x.network = dst) :
    (v = o ∧ (PathOk asD 0 x ∧ x.asPath.size = 0) ∧ x.nonRouting = true) ∨
    (∃ l ∈ r.bgpLinks, ∃ x' ∈ (X l.sender).bgpBest, x'.network = dst ∧ Recv l.session x' x) := by
  have hf := hF.routers v r hr
  rcases bgpCandidates_from' hc hx with
    ⟨nm, hnm, pol, hpol, y, hy, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, e, he, hz⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hxys⟩
  · left
    have hyd : y.network = dst := by rw [← redistribute_network hred]; exact hxd
    have hyb : y.isBgpRoute = false := by
      cases hb : y.isBgpRoute
      · rfl
      · rw [redistribute_bgpRoute hb] at hred; cases hred
    have hyr : y ∈ r.base := (hX v).2.2 y hy hyd hyb r hr
    exact ⟨(hf.baseDst y hyr hyd).1, hf.orig p hp y hyr hyd nm hnm pol hpol x hred,
      redistribute_nonRouting hred⟩
  · rw [hf.ann] at ha; simp at ha
  · right
    have hlf := hf.links l hl
    obtain ⟨hsend, hebr, _⟩ := hlf.send k hk
    obtain ⟨x', hx', hex⟩ := exports_from hxs hebr hlf.addPath hlf.gen he
    obtain ⟨pre, hpre, rfl⟩ := exportRoute_some hsend hex
    have hrecv := import_recv hlf.ebgp hsend.sendC hsend.sendE hlf.importPol hpre hz
    exact ⟨l, hl, x', hx', by rw [← hrecv.network]; exact hxd, hrecv⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys x hxys
    rw [(hf.proc p hp).2.2] at ha; simp at ha

/-- No router sends `o` a route for the destination that it keeps. -/
theorem no_recv_at_o (hF : Facts N o D asD) {r : Router} (hr : N.routers[o]? = some r)
    {X : Nat → RouterState} (hX : ∀ k, InvN N D asD k (X k)) {l : BgpLink} (hl : l ∈ r.bgpLinks)
    {x' x : Route} (hx' : x' ∈ (X l.sender).bgpBest) (hxd : x'.network = dst)
    (hrecv : Recv l.session x' x) : False := by
  have hf := hF.routers o r hr
  have hlf := hf.links l hl
  obtain ⟨k, hk⟩ : ∃ k, N.routers[l.sender]? = some k :=
    ⟨N.routers[l.sender]'hlf.lt, by simp [hlf.lt]⟩
  have hkf := hF.routers l.sender k hk
  have hpk := (hX l.sender).2.1 x' hx' hxd
  have hD := hkf.dpos hlf.ne
  obtain ⟨a, ha0, hca⟩ := contains_zero hpk (by have := hpk.2.2.2.2.1; omega) l.session.remoteAs
  rw [(hf.atO rfl).2 l hl a ha0, hrecv.noLoop] at hca
  cases hca

/-- The destination candidates satisfy the invariant; at `o` they are originated (and marked
non-routing), elsewhere received. -/
theorem cand_ok (hF : Facts N o D asD) {v : Nat} {r : Router} (hr : N.routers[v]? = some r)
    {p : BgpProcess} (hp : r.bgp = some p) {X : Nat → RouterState}
    (hX : ∀ k, InvN N D asD k (X k)) {oldMain : Rib} {cands : Array Route}
    (hc : r.bgpCandidates N.routers p X (X v) oldMain #[] = .ok cands) {x : Route}
    (hx : x ∈ cands) (hxd : x.network = dst) :
    PathOk asD (D v) x ∧ (v = o → x.nonRouting = true ∧ x.asPath.size = 0) ∧
    (v ≠ o → ∃ l ∈ r.bgpLinks, ∃ x' ∈ (X l.sender).bgpBest, x'.network = dst ∧
      Recv l.session x' x) := by
  have hf := hF.routers v r hr
  rcases cand_dst hF hr hp hX hc hx hxd with ⟨rfl, hpo, hnr⟩ | ⟨l, hl, x', hx', hxd', hrecv⟩
  · refine ⟨?_, fun _ => ⟨hnr, hpo.2⟩, fun h => absurd rfl h⟩
    rw [(hf.atO rfl).1]; exact hpo.1
  · have hlf := hf.links l hl
    have hpk := (hX l.sender).2.1 x' hx' hxd'
    refine ⟨pathOk_recv hrecv hpk hlf.asRemote hlf.tri, fun hvo => ?_,
      fun _ => ⟨l, hl, x', hx', hxd', hrecv⟩⟩
    subst hvo
    exact (no_recv_at_o hF hr hX hl hx' hxd' hrecv).elim

/-- What an update's main RIB is made of, for routers with the facts. -/
theorem step_main (hF : Facts N o D asD) {v : Nat} {r : Router} (hr : N.routers[v]? = some r)
    {X : Nat → RouterState} {st : RouterState} (hst : r.step N.routers X #[] = .ok st) :
    ∃ p cands, r.bgp = some p ∧
      r.bgpCandidates N.routers p X (X v) (Rib.ofRoutes (X v).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X v).main) (X v).bgp cands ∧
      st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have hf := hF.routers v r hr
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hf.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  rw [hf.index] at hbgp hospf hisis hstat hgens
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hc, heq, ?_⟩
  rw [hmain]
  have h1 : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [hf.cstat] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have h2 : gens = #[] := by
    unfold Router.generated at hgens
    simp [hf.gen, pure, Except.pure] at hgens
    first | exact hgens.symm | exact hgens
  have h3 : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    simp [hf.ospf, pure, Except.pure] at hospf
    rw [← hospf]
  have h4 : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    simp [hf.isis, pure, Except.pure] at hisis
    rw [← hisis]
  have h5 : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    obtain ⟨he, hi, _⟩ := hf.proc p hp
    simp [exposed, Bgp.ribSettings, he, hi]
  rw [h1, h2, h3, h4, hp]
  simp only [h5, Array.append_empty]

/-- **Updates keep the invariant.** -/
theorem step_inv (hF : Facts N o D asD) {v : Nat} {r : Router} (hr : N.routers[v]? = some r)
    {X : Nat → RouterState} (hX : ∀ k, InvN N D asD k (X k)) {st : RouterState}
    (hst : r.step N.routers X #[] = .ok st) : InvN N D asD v st := by
  have hf := hF.routers v r hr
  obtain ⟨p, cands, hp, hc, heq, hmain⟩ := step_main hF hr hst
  have hbest : ∀ x ∈ st.bgpBest, x.network = dst → PathOk asD (D v) x := by
    intro x hx hxd
    have hx' : x ∈ cands := by
      have h2 : x ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X v).main) (X v).bgp cands).2 := by
        rw [← heq]; exact hx
      exact mem_selectBgp (Or.inr h2)
    exact (cand_ok hF hr hp hX hc hx' hxd).1
  refine ⟨step_fwd hst hf.fwd (fun k => (hX k).1) (by simp), hbest, ?_⟩
  intro y hy hyd hyb r' hr'
  rw [hr] at hr'; cases hr'
  rw [hmain] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
  · exact hy
  · have hy := (Array.mem_filter.mp hy).1
    have := hbest y hy hyd
    simp [Route.isBgpRoute, this.1, this.2.1] at hyb

end

end FatTree.Sol
