import experiments.fattree.runs.trial.Generic

/-!
# The converged predicates and their verification conditions (one router or one link each)
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The router's main RIB resolves the addresses of all its BGP neighbors. -/
def QConn (r : Router) (s : RouterState) : Prop :=
  ∀ l ∈ r.bgpLinks, Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true

/-- The main RIB holds a base (connected) route for the destination. -/
def QDstMain (r : Router) (s : RouterState) : Prop :=
  ∃ y ∈ s.main, y.network = dst ∧ y ∈ r.base ∧ y.isBgpRoute = false

/-- The router selects a route for the destination, and every route it selects for it has a
path of at most `dv` ASes. -/
def QRoute (dv : Nat) (s : RouterState) : Prop :=
  (∃ x ∈ s.bgpBest, x.network = dst) ∧ ∀ x ∈ s.bgpBest, x.network = dst → x.asPath.size ≤ dv

section
variable {N : Network} {o : Nat} {D asD : Nat → Nat}

theorem conn_root (hF : Facts N o D asD) {v : Nat} {r : Router} (hr : N.routers[v]? = some r)
    {X : Nat → RouterState} (hX : ∀ k, InvN N D asD k (X k)) {st : RouterState}
    (hst : r.step N.routers X #[] = .ok st) : QConn r st := by
  have hf := hF.routers v r hr
  obtain ⟨p, cands, hp, hc, heq, hmain⟩ := step_main hF hr hst
  have hinv := step_inv hF hr hX hst
  intro l hl
  obtain ⟨y, hy, hynr, hynet⟩ := hf.res l hl
  obtain ⟨z, hz, hzn⟩ := mainRib_nonempty (rs := r.base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨y, Array.mem_append_left _ hy, rfl, hynr⟩
  have hzf : z.nonForwarding = false := (AllFwd.tables hinv.1).1 z (hmain ▸ hz)
  rw [hmain]
  exact resolvable_mainRib hz hzf (len := y.network.len.val) y.network.len.isLt
    (hzn.trans hynet)

theorem dstMain_root (hF : Facts N o D asD) {r : Router} (hr : N.routers[o]? = some r)
    {X : Nat → RouterState} (hX : ∀ k, InvN N D asD k (X k)) {st : RouterState}
    (hst : r.step N.routers X #[] = .ok st) : QDstMain r st := by
  have hf := hF.routers o r hr
  obtain ⟨p, cands, hp, hc, heq, hmain⟩ := step_main hF hr hst
  obtain ⟨y, hy, hyd⟩ := hf.hasDst rfl
  obtain ⟨z, hz, hzn⟩ := mainRib_nonempty (rs := r.base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨y, Array.mem_append_left _ hy, hyd, (hf.baseDst y hy hyd).2.2⟩
  have hzb : z ∈ r.base := by
    rcases Array.mem_append.mp (mem_mainRib hz) with hz' | hz'
    · exact hz'
    · obtain ⟨hz', hznr⟩ := Array.mem_filter.mp hz'
      have h2 : z ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X o).main) (X o).bgp cands).2 := by
        rw [← heq]; exact hz'
      have := ((cand_ok hF hr hp hX hc (mem_selectBgp (Or.inr h2)) (hzn)).2.1 rfl).1
      simp [this] at hznr
  refine ⟨z, hmain ▸ hz, hzn, hzb, (hf.baseDst z hzb (hzn)).2.1⟩

theorem route_root (hF : Facts N o D asD) {r : Router} (hr : N.routers[o]? = some r)
    {X : Nat → RouterState} (hX : ∀ k, InvN N D asD k (X k)) (hown : QDstMain r (X o))
    {st : RouterState} (hst : r.step N.routers X #[] = .ok st) : QRoute (D o) st := by
  have hf := hF.routers o r hr
  obtain ⟨p, cands, hp, hc, heq, hmain⟩ := step_main hF hr hst
  obtain ⟨y, hy, hyd, hyb, _⟩ := hown
  obtain ⟨nm, hnm, pol, hpol, z, hz⟩ := hf.origEx rfl p hp y hyb hyd
  obtain ⟨c, hc', hcn⟩ := cands_of_originated hc hnm hpol hy hz
  have hcd : c.network = dst := by rw [hcn, redistribute_network hz, hyd]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X o).main) (old := (X o).bgp) hc'
  refine ⟨⟨b, ?_, hbn.trans hcd⟩, ?_⟩
  · have : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X o).main) (X o).bgp cands).2 := by
      rw [← heq]
    rw [this]; exact hb
  · intro x hx hxd
    have h2 : x ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X o).main) (X o).bgp cands).2 := by
      rw [← heq]; exact hx
    have := ((cand_ok hF hr hp hX hc (mem_selectBgp (Or.inr h2)) hxd).2.1 rfl).2
    omega

theorem prefCmp_shorter {a b : Route} (hw : (a.bgp.getD {}).weight = (b.bgp.getD {}).weight)
    (hlp : (a.bgp.getD {}).localPreference = (b.bgp.getD {}).localPreference)
    (hpr : a.protocol = b.protocol)
    (hlen : (a.bgp.getD {}).asPath.length < (b.bgp.getD {}).asPath.length) :
    Bgp.prefCmp b a < 0 ∧ Bgp.prefCmp a b > 0 := by
  have h1 : Bgp.cmpLower (b.bgp.getD {}).asPath.length (a.bgp.getD {}).asPath.length = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher]; omega
  have h2 : Bgp.cmpLower (a.bgp.getD {}).asPath.length (b.bgp.getD {}).asPath.length = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher]; omega
  constructor
  · simp [Bgp.prefCmp, hw, hlp, hpr, Bgp.cmpHigher, h1]
  · simp [Bgp.prefCmp, hw, hlp, hpr, Bgp.cmpHigher, h2]

theorem route_edge (hF : Facts N o D asD) {v : Nat} {r : Router} (hr : N.routers[v]? = some r)
    (hvo : v ≠ o) {l : BgpLink} (hl : l ∈ r.bgpLinks) (hD : D v = D l.sender + 1)
    {X : Nat → RouterState} (hX : ∀ k, InvN N D asD k (X k))
    (hsrc : QRoute (D l.sender) (X l.sender)) (hown : QConn r (X v))
    {st : RouterState} (hst : r.step N.routers X #[] = .ok st) : QRoute (D v) st := by
  have hf := hF.routers v r hr
  have hlf := hf.links l hl
  obtain ⟨p, cands, hp, hc, heq, hmain⟩ := step_main hF hr hst
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X v).main) (X v).bgp cands).2 := by
    rw [← heq]
  obtain ⟨k, hk⟩ : ∃ k, N.routers[l.sender]? = some k :=
    ⟨N.routers[l.sender]'hlf.lt, by simp [hlf.lt]⟩
  obtain ⟨hsend, hebr, hkb⟩ := hlf.send k hk
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkb
  -- the sender's route, exported and imported
  obtain ⟨⟨x, hx, hxd⟩, hall⟩ := hsrc
  have hxs := hall x hx hxd
  have hpx := (hX l.sender).2.1 x hx hxd
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hpx.1
  have hna : attrs.communities.contains Bgp.noAdvertise = false := by
    have := hpx.2.2.1; simpa [Route.communities, hattrs] using this
  have hne : attrs.communities.contains Bgp.noExport = false := by
    have := hpx.2.2.2.1; simpa [Route.communities, hattrs] using this
  obtain ⟨pre, _, hpre, _⟩ := preExport_some hattrs hsend.ebgp hsend.allow hna hne
  have he := exportRoute_of_pre hsend hpre
  obtain ⟨xs, hxs'⟩ := bgpCandidates_exports hc hl (by simpa using hk)
  have hexm := exports_mem' hxs' hpk hlf.addPath hlf.adv hx he
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ x.asPath)
      l.session.localAs = false := by
    cases hcl : Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ x.asPath)
      l.session.localAs
    · rfl
    · exfalso
      rcases contains_bound hpx hcl with h | h
      · have := hlf.asLocal; rw [h, hlf.asRemote] at this; omega
      · rw [hlf.asLocal] at h; omega
  obtain ⟨z, hz⟩ := import_some (c := r.config) hlf.ebgp hsend.sendC hsend.sendE hlf.importPol hpre hloop
  have hrz := import_recv hlf.ebgp hsend.sendC hsend.sendE hlf.importPol hpre hz
  have hres : resolvedIn (Rib.ofRoutes (X v).main) z = true := by
    simp [resolvedIn, hrz.nextHop, hown l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k (by simpa using hk) xs hxs' _ hexm z hz hres
  have hyd : y.network = dst := by
    have := congrArg (·.1) hyk; simp [sourceKey] at this; rw [this, hrz.network, hxd]
  -- the dominant candidates: those with short paths
  have hS : ∀ c ∈ cands, c.network = dst → c.asPath.size ≤ D v ∨ c.asPath.size > D v := by
    intro c _ _; omega
  have hy_short : y.asPath.size ≤ D v := by
    obtain ⟨l', hl', x'', hx'', hxd'', hr''⟩ := (cand_ok hF hr hp hX hc hy hyd).2.2 hvo
    have hfrom : y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) := by
      have := congrArg (·.2.1) hyk; simpa [sourceKey] using this
    rw [hr''.from_, hrz.from_] at hfrom
    have hip : l'.session.remoteIp = l.session.remoteIp := by simpa using hfrom
    have hsnd := hf.inj l hl l' hl' hip
    rw [hsnd] at hx''
    have := hall x'' hx'' hxd''
    rw [hr''.asPath]; simp; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (X v).main) (old := (X v).bgp) hy
    exact ⟨b, hbest ▸ hb, hbn.trans hyd⟩
  · intro b hb hbd
    rw [hbest] at hb
    refine selectBgp_dominant (p := dst) (S := fun c => c.asPath.size ≤ D v)
      ⟨y, hy, hyd, hy_short⟩ ?_ b hb hbd
    intro c hc' hcd hcS s hs hsd hsS igp arr
    obtain ⟨hpc, _, hc3⟩ := cand_ok hF hr hp hX hc hc' hcd
    obtain ⟨lc, _, xc, _, _, hrc⟩ := hc3 hvo
    obtain ⟨hps, _, hs3⟩ := cand_ok hF hr hp hX hc hs hsd
    obtain ⟨ls, _, xs', _, _, hrs⟩ := hs3 hvo
    have hlt : (s.bgp.getD {}).asPath.length < (c.bgp.getD {}).asPath.length := by
      rw [length_eq hpc, length_eq hps]; simp at hcS; omega
    obtain ⟨h1, h2⟩ := prefCmp_shorter (by rw [hrs.weight, hrc.weight])
      (by rw [hrs.lp, hrc.lp]) (by rw [hrs.protocol, hrc.protocol]) hlt
    exact Bgp.beats_of_prefCmp _ (by simp [BgpAttrs.isTrackableLocal, hrs.mech])
      (by simp [BgpAttrs.isTrackableLocal, hrc.mech]) h1 h2 igp arr

end

end FatTree.Sol
