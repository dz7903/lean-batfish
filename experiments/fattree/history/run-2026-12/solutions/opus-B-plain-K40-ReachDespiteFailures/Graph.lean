import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Lemmas

/-! # The converged predicates and the verification conditions of the CB-graph -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Reasoning

/-- The indices of the converged predicates. -/
inductive Idx
  /-- The main RIB resolves the neighbors' addresses (and, at `edge0_0`, holds the connected
  route of the destination). -/
  | conn
  /-- The router selects a route for the destination that it advertises, and every route for
  the destination it selects is no longer than its distance to `edge0_0`. -/
  | sel
  deriving DecidableEq, Hashable, Repr

/-- The converged predicates. -/
def QN (N : Network) (org : Nat) (cdst : Route) (i : Nat) : Idx → RouterState → Prop
  | .conn, s => (∀ r ∈ N.routers[i]?, ∀ l ∈ r.bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true) ∧ (i = org → cdst ∈ s.main)
  | .sel, s => (∃ y ∈ s.bgpBest, y.network = dst ∧
      ((Rib.ofRoutes s.main).isActive y = true ∨ (y.bgp.map (·.receivedFrom)) = some .self)) ∧
      ∀ y ∈ s.bgpBest, y.network = dst → y.asPath.length ≤ dR N i

theorem org_lt {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true) :
    org < N.size := by
  obtain ⟨_, ⟨ro, hof⟩, _⟩ := check_parts hc
  have := hof.router
  rcases Nat.lt_or_ge org N.size with h | h
  · exact h
  · rw [Array.getElem?_eq_none h] at this; cases this

theorem origin_router {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {ro : Router} (hof : OriginFacts N org cdst ro) : ro = N.routers[org]'(org_lt hc) := by
  have := hof.router
  rw [Array.getElem?_eq_getElem (org_lt hc)] at this
  exact (Option.some.inj this).symm

theorem dR_org {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true) :
    dR N org = 0 := by
  obtain ⟨_, ⟨ro, hof⟩, _⟩ := check_parts hc
  simp [dR, hof.as, dAs]

/-- The conclusion of the CB-roots `conn`. -/
theorem conn_step {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {i : Nat} (hi : i < N.size) {X : Nat → RouterState} (hX : ∀ k, InvN N k (X k))
    {st : RouterState} (h : N.routers[i].step N.routers X #[] = .ok st) :
    QN N org cdst i .conn st := by
  obtain ⟨_, ⟨ro, hof⟩, hrf⟩ := check_parts hc
  have hf := hrf i hi
  obtain ⟨p, cands, hp, hcands, hres, hmain⟩ := step_shape hc hi h
  have hinv := step_inv hc hi hX h
  refine ⟨fun r hr l hl => ?_, fun hio => ?_⟩
  · rw [Array.getElem?_eq_getElem hi] at hr
    cases hr
    obtain ⟨_, ⟨x, hx, hxnr, hxn⟩, _⟩ := hf.links l hl
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[i].base ++
      st.bgpBest.filter (!·.nonRouting)) ⟨x, Array.mem_append_left _ hx, rfl, hxnr⟩
    rw [← hmain] at hy
    have hyf : y.nonForwarding = false := hinv.1.tables.1 y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hyf x.network.len.isLt (hyn.trans hxn)
  · subst hio
    have hro := origin_router hc hof
    subst hro
    rw [hmain]
    refine mem_mainRib_of_sameKey (Array.mem_append_left _ hof.mem) hof.routing fun y hy hyn hynr => ?_
    rcases Array.mem_append.mp hy with hy | hy
    · exact hof.pref y hy (hyn.trans hof.network) hynr
    · obtain ⟨hy, _⟩ := Array.mem_filter.mp hy
      have hyc : y ∈ cands := mem_selectBgp (Or.inr (by rw [← hres]; exact hy))
      obtain ⟨_, _, h3⟩ := cands_ok hc hi hX hp hcands y hyc
      rcases h3 (hyn.trans hof.network) with ⟨_, hnr, _⟩ | ⟨hne, _⟩
      · rw [hnr] at hynr; cases hynr
      · exact absurd rfl hne


/-- At `edge0_0`, whose main RIB holds the connected route of the destination, the candidates
include a route for the destination. -/
theorem cands_has_origin {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {X : Nat → RouterState} {p : BgpProcess}
    (hp : (N.routers[org]'(org_lt hc)).bgp = some p) {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (hcd : cdst ∈ old.main)
    (h : (N.routers[org]'(org_lt hc)).bgpCandidates N.routers p X old oldMain #[] = .ok cands) :
    ∃ c ∈ cands, c.network = dst := by
  obtain ⟨_, ⟨ro, hof⟩, hrf⟩ := check_parts hc
  have hf := hrf org (org_lt hc)
  have hro := origin_router hc hof
  subst hro
  obtain ⟨p', hp', pol, hpol, y0, hy0, hy0n⟩ := hof.red
  rw [hp] at hp'; cases hp'
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if (N.routers[org]'(org_lt hc)).config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simp [hf.rib]
  obtain ⟨zs, hzs0⟩ := collect_each horig hmem
  have hzs := hzs0
  simp only [hpol] at hzs
  have hz : y0 ∈ zs := collect_mem hzs (x := cdst) (Array.mem_toList_iff.mpr hcd) (zs := #[y0])
    (by simp [hy0, bind, Except.bind, pure, Except.pure]) (by simp)
  have ho : y0 ∈ originated := collect_mem horig hmem hzs0 hz
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p ho
  obtain ⟨c, hc', hkey⟩ := evictSameSource_source
    (Array.mem_append_left aggs (Array.mem_append_left _ hy1))
  exact ⟨c, hc', (congrArg Prod.fst hkey).trans (hy1n.trans hy0n)⟩

/-- The conclusion of the CB-root `sel` of `edge0_0`. -/
theorem sel_origin_step {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {X : Nat → RouterState} (hX : ∀ k, InvN N k (X k)) (hown : QN N org cdst org .conn (X org))
    {st : RouterState} (h : (N.routers[org]'(org_lt hc)).step N.routers X #[] = .ok st) :
    QN N org cdst org .sel st := by
  obtain ⟨p, cands, hp, hcands, hres, _⟩ := step_shape hc (org_lt hc) h
  obtain ⟨c, hcm, hcn⟩ := cands_has_origin hc hp (hown.2 rfl) hcands
  have hok := cands_ok hc (org_lt hc) hX hp hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X org).main) (old := (X org).bgp) hcm
  rw [← hres] at hb
  have horg : ∀ y ∈ st.bgpBest, y.network = dst → y.asPath = #[] ∧
      (y.bgp.map (·.receivedFrom)) = some .self := by
    intro y hy hyn
    have hyc : y ∈ cands := mem_selectBgp (Or.inr (by rw [← hres]; exact hy))
    obtain ⟨h1, _, h3⟩ := hok y hyc
    rcases h3 hyn with ⟨_, _, hpath, _, _, hself⟩ | ⟨hne, _⟩
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
      rw [ha] at hpath
      simp only [Option.map_some, Option.some.injEq] at hpath
      exact ⟨by simp [Route.asPath, ha, hpath], hself⟩
    · exact absurd rfl hne
  refine ⟨⟨b, hb, hbn.trans hcn, Or.inr (horg b hb (hbn.trans hcn)).2⟩, fun y hy hyn => ?_⟩
  rw [(horg y hy hyn).1]
  simp [AsPath.length]


theorem length_of {y : Route} {B : BgpAttrs} {s : AsSet} {p : AsPath} (hy : y.bgp = some B)
    (hB : B.asPath = #[s] ++ p) (hg : GoodL (s :: p.toList)) : y.asPath.length = p.size + 1 := by
  have hg' : GoodL (#[s] ++ p).toList := by simpa using hg
  rw [Route.asPath, hy, Option.map_some, Option.getD_some, hB, asPath_length hg']
  simp [Nat.add_comm]

/-- The attributes of a learned candidate for the destination that decide its preference. -/
theorem learned_attrs {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {i : Nat} (hi : i < N.size) {X : Nat → RouterState} {y : Route} (hy : Learned N i X y)
    (hn : y.network = dst) :
    (y.bgp.getD {}).weight = 0 ∧ (y.bgp.getD {}).localPreference = 100 ∧ y.protocol = .bgp ∧
      (y.bgp.getD {}).isTrackableLocal = false ∧ (y.bgp.getD {}).asPath.length = y.asPath.length ∧
      y.nonRouting = false ∧ y.metric = 0 ∧
      ∃ l ∈ N.routers[i].bgpLinks, y.admin = Bgp.adminCost l.session.localEnd.process .bgp ∧
        (y.bgp.map (·.receivedFrom)) = some (.ip l.session.remoteIp) ∧
        ∃ x ∈ (X l.sender).bgpBest, x.network = dst ∧ ∃ a, x.bgp = some a ∧
          GoodL (AsSet.single l.session.remoteAs :: a.asPath.toList) ∧
          y.asPath.length = a.asPath.size + 1 := by
  obtain ⟨l, hl, x, hx, hxn, a, hxa, _, _, _, _, hyb, hym, hynr, hyp, hya, hgood⟩ :=
    learned_dst hc hi hy hn
  refine ⟨by simp [hyb], by simp [hyb], hyp, by simp [hyb, BgpAttrs.isTrackableLocal], ?_, hynr, hym,
    l, hl, hya, by simp [hyb], x, hx, hxn, a, hxa, hgood, length_of hyb rfl hgood⟩
  simp [Route.asPath, hyb]

theorem beats {st : Bgp.RibSettings} {c s : Route}
    (hcw : (c.bgp.getD {}).weight = 0) (hcl : (c.bgp.getD {}).localPreference = 100)
    (hcp : c.protocol = .bgp) (hct : (c.bgp.getD {}).isTrackableLocal = false)
    (hsw : (s.bgp.getD {}).weight = 0) (hsl : (s.bgp.getD {}).localPreference = 100)
    (hsp : s.protocol = .bgp) (hst : (s.bgp.getD {}).isTrackableLocal = false)
    (hlen : (s.bgp.getD {}).asPath.length < (c.bgp.getD {}).asPath.length) (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  refine Bgp.beats_of_prefCmp st hst hct ?_ ?_ igp arr
  · simp only [Bgp.prefCmp, hcw, hcl, hcp, hsw, hsl, hsp]
    simp [Bgp.cmpHigher, Bgp.cmpLower, Bgp.aggregatePreference, hlen, Nat.not_lt.mpr (Nat.le_of_lt hlen)]
  · simp only [Bgp.prefCmp, hcw, hcl, hcp, hsw, hsl, hsp]
    simp [Bgp.cmpHigher, Bgp.cmpLower, Bgp.aggregatePreference, hlen, Nat.not_lt.mpr (Nat.le_of_lt hlen)]


/-- The conclusion of a CB-edge: over the link `l` from a router one step closer to `edge0_0`. -/
theorem sel_edge_step {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {v : Nat} (hv : v < N.size) {X : Nat → RouterState} (hX : ∀ k, InvN N k (X k))
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (hd : dR N v = dR N l.sender + 1)
    (hsrc : QN N org cdst l.sender .sel (X l.sender)) (hown : QN N org cdst v .conn (X v))
    {st : RouterState} (h : N.routers[v].step N.routers X #[] = .ok st) :
    QN N org cdst v .sel st := by
  obtain ⟨_, _, hrf⟩ := check_parts hc
  have hf := hrf v hv
  obtain ⟨⟨k, hlf⟩, _, hdistinct⟩ := hf.links l hl
  have hvorg : v ≠ org := by
    intro hvo; subst hvo; rw [dR_org hc] at hd; omega
  obtain ⟨p, cands, hp, hcands, hres, hmain⟩ := step_shape hc hv h
  have hok := cands_ok hc hv hX hp hcands
  -- The route of the source.
  obtain ⟨⟨yu, hyu, hyun, hkeep⟩, hlen_u⟩ := hsrc
  have hbu := (hX l.sender).2.1 yu hyu
  obtain ⟨a, ha, hgood, hlenge, hcom, _⟩ := hbu.2.2 hyun
  have hsize : a.asPath.size ≤ dR N l.sender := by
    have := hlen_u yu hyu hyun
    rwa [Route.asPath, ha, Option.map_some, Option.getD_some, asPath_length hgood] at this
  -- Its export to `v`.
  have hrev : l.session.reverse.isEbgp = true := by simp [Bgp.Session.reverse, hlf.ebgp]
  have hpre := preExport_eq hrev ha hlf.mode hcom
  have hexp := exportRoute_eq hlf.trivial hpre
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hlf.sender
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hlf.kbgp
  have hxe := exports_mem' hxs hpk (by simp [Bgp.Session.reverse, hlf.ebgp]) hyu
    (hkeep.imp id fun h => ⟨hlf.krib, h⟩) hexp
  generalize hxedef : Bgp.postExport l.session.reverse yu.nextHopIp? (preOut l.session.reverse yu a)
    = xe at hxe
  obtain ⟨b, hb⟩ : ∃ b, xe.bgp = some b := by
    rw [← hxedef]; exact ⟨_, rfl⟩
  have hbp : b.asPath = #[AsSet.single l.session.remoteAs] ++ a.asPath := by
    rw [← hxedef] at hb
    simp [Bgp.postExport, preOut, Bgp.Session.reverse, hlf.ebgp] at hb
    rw [← hb]
  have hnh : xe.nextHopIp? = some l.session.remoteIp := by
    rw [← hxedef]
    simp [Bgp.postExport, preOut, Route.nextHopIp?, Bgp.Session.reverse, hlf.ebgp]
  have hxen : xe.network = dst := by
    rw [← hxedef]; simpa [Bgp.postExport, preOut] using hyun
  -- Its import at `v`: the path does not contain the AS of `v`.
  have hgood2 := goodL_hop hlf hgood hlenge
  have hcont : Bgp.AsPath.containsAs b.asPath l.session.localAs = false := by
    rw [hbp, containsAs_cons]
    refine containsAs_false (p := (AsSet.single l.session.remoteAs :: a.asPath.toList).toArray)
      (by simpa using hgood2) ?_
    rw [hlf.localAs]
    unfold dR at hd hsize
    simp; omega
  have himp := importRoute_eq (c := N.routers[v].config) hlf.ebgp hlf.noImport hb hcont hnh
  have hresd : resolvedIn (Rib.ofRoutes (X v).main) (impOut l.session xe l.session.remoteIp b) = true := by
    simp only [resolvedIn, impOut]
    simp [hown.1 N.routers[v] (by simp [Array.getElem?_eq_getElem hv]) l hl]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcands).2 l hl k hlf.sender xs hxs xe hxe _ himp hresd
  have hy'n : y'.network = dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey, impOut] at this
    rw [this, hxen]
  -- The candidate `y'` came over the same link, from a best path of the source.
  have hlearned : ∀ c ∈ cands, c.network = dst → Learned N v X c := by
    intro c hc' hcn
    obtain ⟨_, _, h3⟩ := hok c hc'
    rcases h3 hcn with ⟨hio, _⟩ | ⟨_, hlrn⟩
    · exact absurd hio hvorg
    · exact hlrn
  obtain ⟨_, _, _, _, _, _, _, l', hl', _, hrf', x', hx', hx'n, a', hx'a, hgood', hlen'⟩ :=
    learned_attrs hc hv (hlearned y' hy' hy'n) hy'n
  have hsame : l'.sender = l.sender := by
    apply hdistinct l' hl'
    have := congrArg (fun z => z.2.1) hkey
    simp only [sourceKey, impOut, Option.map_some] at this
    rw [this] at hrf'
    simpa using hrf'.symm
  rw [hsame] at hx'
  have hbx' := (hX l.sender).2.1 x' hx'
  obtain ⟨a'', ha'', hgood'', _, _, _⟩ := hbx'.2.2 hx'n
  rw [hx'a] at ha''; cases ha''
  have hsize' : a'.asPath.size ≤ dR N l.sender := by
    have := hlen_u x' hx' hx'n
    rwa [Route.asPath, hx'a, Option.map_some, Option.getD_some, asPath_length hgood''] at this
  -- Shorter routes win.
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X v).main)
    (old := (X v).bgp) (p := dst) (S := fun c => c.asPath.length ≤ dR N v)
    ⟨y', hy', hy'n, show y'.asPath.length ≤ dR N v by omega⟩ (by
      intro c hc' hcn hnS s hs hsn hS igp arr
      obtain ⟨hcw, hcl, hcp, hct, hcl', _⟩ := learned_attrs hc hv (hlearned c hc' hcn) hcn
      obtain ⟨hsw, hsl, hsp, hst, hsl', _⟩ := learned_attrs hc hv (hlearned s hs hsn) hsn
      exact beats hcw hcl hcp hct hsw hsl hsp hst (by rw [hcl', hsl']; omega) igp arr)
  rw [← hres] at hdom
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X v).main) (old := (X v).bgp) hy'
  rw [← hres] at hb'
  rw [hy'n] at hb'n
  refine ⟨⟨b', hb', hb'n, Or.inl ?_⟩, fun z hz hzn => hdom z hz hzn⟩
  -- The selected route is active in the main RIB.
  have hb'c : b' ∈ cands := mem_selectBgp (Or.inr (by rw [← hres]; exact hb'))
  obtain ⟨_, _, _, _, _, hbnr, hbm, lb, hlb, hba, _⟩ := learned_attrs hc hv (hlearned b' hb'c hb'n) hb'n
  rw [hmain]
  refine isActive_mainRib (mem_mainRib_of_sameKey
    (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩)) hbnr ?_)
  intro z hz hzn hznr
  rw [hb'n] at hzn
  rcases Array.mem_append.mp hz with hz | hz
  · exact absurd (hf.baseDst z hz hzn hznr) hvorg
  · have hzc : z ∈ cands := mem_selectBgp (Or.inr (by rw [← hres]; exact (Array.mem_filter.mp hz).1))
    obtain ⟨_, _, _, _, _, _, hzm, lz, hlz, hza, _⟩ := learned_attrs hc hv (hlearned z hzc hzn) hzn
    simp [Rib.mainPreference, hza, hba, hzm, hbm, hf.admin lz hlz lb hlb]

end FatTree.Trial
