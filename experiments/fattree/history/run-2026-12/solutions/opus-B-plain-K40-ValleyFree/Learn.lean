import experiments.fattree.runs.trial.Policy
set_option linter.unusedSimpArgs false

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem filter_empty (p : Community → Bool) : CommunitySet.filter {} p = {} := rfl

theorem preExport_spec {s : Bgp.Session} {x : Route} {attrs : BgpAttrs} (hb : x.bgp = some attrs)
    (hc : attrs.communities = {}) (hebgp : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s x = some pre ∧ pre.network = x.network ∧ pre.nextHop = .discard ∧
      pre.protocol = .bgp ∧ pre.generated = x.generated ∧
      ∃ a', pre.bgp = some a' ∧ a'.asPath = attrs.asPath ∧ a'.communities = {} := by
  unfold Bgp.preExport
  simp [hb, hc, hebgp, hmode, Bgp.allowAsPathOut, CommunitySet.contains, Bgp.preExport.reflectedClusterList]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩

/-- What a route exported over an eBGP session with the standard policy looks like. -/
structure Exported (s : Bgp.Session) (x e : Route) : Prop where
  network : e.network = x.network
  asPath : e.asPath = #[AsSet.single s.localAs] ++ x.asPath
  communities : e.communities = {}
  nextHop : e.nextHop = .ip s.localIp
  protocol : e.protocol = .bgp
  generated : e.generated = x.generated
  bgp : e.bgp.isSome = true
  weight : (e.bgp.getD {}).weight = 0
  localPref : (e.bgp.getD {}).localPreference = 100

theorem export_spec {kc : Configuration} {s : Bgp.Session} {x : Route} {attrs : BgpAttrs}
    (hstd : stdExportB kc s.localEnd.af.exportPolicy = true)
    (hb : x.bgp = some attrs) (hc : attrs.communities = {}) (hebgp : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ e, Bgp.exportRoute kc s x = .ok (some e) ∧ Exported s x e := by
  obtain ⟨pre, hpre, hn, hnh, hpr, hg, a', hb', ha, hc'⟩ := preExport_spec hb hc hebgp hmode
  refine ⟨_, by rw [exportRoute_std hstd, hpre]; rfl, ?_⟩
  constructor
  · rw [← hn]; rfl
  · simp [Bgp.postExport, Route.asPath, hb', ha, hebgp, hb]
  · simp [Bgp.postExport, Route.communities, hb', hc', hebgp, filter_empty]
    rfl
  · simp [Bgp.postExport, Route.nextHopIp?, hnh, hebgp]
  · simp [Bgp.postExport, hpr]
  · simp [Bgp.postExport, hg]
  · simp [Bgp.postExport]
  · simp [Bgp.postExport]
  · simp [Bgp.postExport, hebgp, BgpAttrs.defaultLocalPreference]

theorem export_eq {kc : Configuration} {s : Bgp.Session} {x : Route} {attrs : BgpAttrs}
    (hstd : stdExportB kc s.localEnd.af.exportPolicy = true)
    (hb : x.bgp = some attrs) (hc : attrs.communities = {}) (hebgp : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always) {e : Route}
    (he : Bgp.exportRoute kc s x = .ok (some e)) : Exported s x e := by
  obtain ⟨e', he', hE⟩ := export_spec (kc := kc) hstd hb hc hebgp hmode
  rw [he'] at he
  cases he
  exact hE

/-- What a route imported over an eBGP session without import policy looks like. -/
structure Imported (l : Bgp.Session) (e y : Route) : Prop where
  network : y.network = e.network
  asPath : y.asPath = e.asPath
  communities : y.communities = e.communities
  nextHop : ∀ ip, e.nextHop = .ip ip → y.nextHop = .ip ip
  protocol : y.protocol = .bgp
  generated : y.generated = e.generated
  bgp : y.bgp.isSome = true
  weight : (y.bgp.getD {}).weight = (e.bgp.getD {}).weight
  localPref : (y.bgp.getD {}).localPreference = (e.bgp.getD {}).localPreference
  mech : (y.bgp.getD {}).originMechanism = .learned
  recv : (y.bgp.getD {}).receivedFrom = .ip l.remoteIp
  nonRouting : y.nonRouting = e.nonRouting

theorem import_spec {c : Configuration} {l : Bgp.Session} {e : Route} (hb : e.bgp.isSome = true)
    (hnh : e.nextHopIp?.isSome = true) (hebgp : l.isEbgp = true) (himp : l.localEnd.af.importPolicy = none)
    (hloop : Bgp.AsPath.containsAs e.asPath l.localAs = false) :
    ∃ y, Bgp.importRoute c l e = .ok (some y) ∧ Imported l e y := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨nh, hnh'⟩ := Option.isSome_iff_exists.mp hnh
  have hloop' : Bgp.AsPath.containsAs attrs.asPath l.localAs = false := by
    simpa [Route.asPath, hattrs] using hloop
  unfold Bgp.importRoute
  simp only [hattrs, hloop', hnh', himp, Option.bind_none]
  refine ⟨_, rfl, ?_⟩
  · constructor <;> simp [Route.asPath, Route.communities, hattrs, hebgp, Route.nextHopIp?]
    intro ip hip
    simp [Route.nextHopIp?, hip] at hnh'
    exact hnh'.symm

theorem import_eq {c : Configuration} {l : Bgp.Session} {e : Route} (hb : e.bgp.isSome = true)
    (hnh : e.nextHopIp?.isSome = true) (hebgp : l.isEbgp = true) (himp : l.localEnd.af.importPolicy = none)
    {y : Route} (hy : Bgp.importRoute c l e = .ok (some y)) :
    Bgp.AsPath.containsAs e.asPath l.localAs = false ∧ Imported l e y := by
  have hloop : Bgp.AsPath.containsAs e.asPath l.localAs = false := by
    cases h : Bgp.AsPath.containsAs e.asPath l.localAs
    · rfl
    · exfalso
      obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
      unfold Bgp.importRoute at hy
      simp only [hattrs] at hy
      have : Bgp.AsPath.containsAs attrs.asPath l.localAs = true := by
        simpa [Route.asPath, hattrs] using h
      simp [this, pure, Except.pure] at hy
  obtain ⟨y', hy', hY⟩ := import_spec (c := c) hb hnh hebgp himp hloop
  rw [hy'] at hy
  cases hy
  exact ⟨hloop, hY⟩

end FatTree.PlainProof
