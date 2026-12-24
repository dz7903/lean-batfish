import experiments.fattree.runs.trial.Cands
set_option linter.unusedSimpArgs false

/-!
# One router's update
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

section
variable (N : Network) (o : Fin N.size) (d : Fin N.size → Nat) (asn : Fin N.size → Nat)

/-- Attributes every route for the destination keeps. -/
structure Attr (x : Route) : Prop where
  bgp : x.bgp.isSome = true
  comms : x.communities = {}
  gen : x.generated = false

/-- **The invariant**: the best paths for the destination are good, and the main RIB holds
for it only base routes and best paths. -/
def Inv (v : Fin N.size) (s : RouterState) : Prop :=
  (∀ x ∈ s.bgpBest, x.network = dst → Good N d asn v x ∧ Attr x) ∧
  (∀ x ∈ s.main, x.network = dst → x ∈ N.routers[v].base ∨ x ∈ s.bgpBest)

/-- What the checks give about a BGP session of router `v`. -/
structure LinkOk (v : Fin N.size) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ v.val
  ebgp : l.session.isEbgp = true
  localAs : l.session.localAs = asn v
  remoteAs : ∀ h : l.sender < N.size, l.session.remoteAs = asn ⟨l.sender, h⟩
  addPath : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  std : ∀ h : l.sender < N.size,
    stdExportB N.routers[l.sender].config l.session.reverse.localEnd.af.exportPolicy = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  imp : l.session.localEnd.af.importPolicy = none
  dist : ∀ h : l.sender < N.size, d v ≤ d ⟨l.sender, h⟩ + 1
  shape : ∀ h : l.sender < N.size, d v = d ⟨l.sender, h⟩ + 1 →
    ∃ t, tierOfAs N (asn ⟨l.sender, h⟩) = some t ∧ T (d ⟨l.sender, h⟩) ++ [t] = T (d v)
  conn : ∃ c ∈ N.routers[v].base, c.nonRouting = false ∧ c.nonForwarding = false ∧ c.admin = 0 ∧
    c.metric = 0 ∧ ∃ len, ∃ hl : len < 33, c.network = Prefix.make l.session.remoteIp ⟨len, hl⟩
  uniq : ∀ l' ∈ N.routers[v].bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender

/-- What a route `edge0_0` originates looks like. -/
structure OrigOk (y : Route) : Prop where
  path : y.asPath = #[]
  attr : Attr y
  weight : 0 < (y.bgp.getD {}).weight
  recv : (y.bgp.getD {}).receivedFrom = .self

/-- What the checks, computed on the network, give. -/
structure Hyps : Prop where
  step : N.stepCheck = true
  index : ∀ v : Fin N.size, N.routers[v].index = v.val
  bgp : ∀ v : Fin N.size, ∃ p, N.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
    (Bgp.ribSettings p).multipath = false
  rib : ∀ v : Fin N.size, N.routers[v].config.exportBgpFromBgpRib = true
  stat : ∀ v : Fin N.size, N.routers[v].conditionalStatics = #[]
  gen : ∀ v : Fin N.size, N.routers[v].vrf.generatedRoutes = #[]
  ospf : ∀ v : Fin N.size, N.routers[v].ospf = none
  isis : ∀ v : Fin N.size, N.routers[v].isis = none
  ann : ∀ v : Fin N.size, N.routers[v].announcements = #[]
  links : ∀ v : Fin N.size, ∀ l ∈ N.routers[v].bgpLinks, LinkOk N d asn v l
  asnInj : ∀ v w, asn v = asn w → v = w
  dO : d o = 0
  edgeD : ∀ v, tier (hostOf N v) = some 0 → d v ≠ 3
  baseDst : ∀ v, v ≠ o → ∀ c ∈ N.routers[v].base, c.network ≠ dst
  origAll : ∀ c ∈ N.routers[o].base, c.network = dst → ∀ p, N.routers[o].bgp = some p →
    ∀ name mech pol, (name, mech) ∈ policiesOf N.routers[o].config p →
      name.bind N.routers[o].config.routingPolicies.find? = some pol →
      ∀ y, Bgp.redistribute N.routers[o].config p pol mech c = .ok (some y) → OrigOk y
  origEx : ∃ c ∈ N.routers[o].base, c.network = dst ∧ c.nonRouting = false ∧ c.admin = 0 ∧
    c.metric = 0 ∧ ∃ p, N.routers[o].bgp = some p ∧ ∃ pol,
      p.redistributionPolicy.bind N.routers[o].config.routingPolicies.find? = some pol ∧
      ∃ y, Bgp.redistribute N.routers[o].config p pol .redistribute c = .ok (some y)

variable {N o d asn}

theorem states_val (Y : N.system.States) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]; rfl

/-- What a router's update is made of, in these networks. -/
theorem update_parts (H : Hyps N o d asn) (v : Fin N.size) (Y : N.system.States) :
    ∃ st p cands, N.system.update v Y #[] = st ∧ N.routers[v].bgp = some p ∧
      p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib (N.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨st, hstep, hupd⟩ := update_ok N H.step v Y #[] (by simp)
  obtain ⟨p, hp, hagg, hmp⟩ := H.bgp v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hstep
  have hidx : N.states Y N.routers[v].index = Y v := by rw [H.index v]; exact states_val Y v
  rw [hidx] at hbgp hospf hisis hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have ho : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    rw [H.ospf v] at hospf
    simp only [pure, Except.pure, Except.ok.injEq] at hospf
    rw [← hospf]
  have hi : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    rw [H.isis v] at hisis
    simp only [pure, Except.pure, Except.ok.injEq] at hisis
    rw [← hisis]
  have hs : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [H.stat v] at hstat
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hstat
    rw [← hstat]
  have hg : gens = #[] := by
    unfold Router.generated at hgens
    rw [H.gen v] at hgens
    simp only [Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgens
    rw [← hgens]
  refine ⟨st, p, cands, hupd, hp, hagg, hmp, hc, hsel, ?_⟩
  rw [hmain, ho, hi, hs, hg, hp]
  simp [exposed, hmp]


variable (N d asn) in
/-- A route learned from a neighbor, and what it looks like. -/
def Learned (v : Fin N.size) (Y : N.system.States) (y : Route) : Prop :=
  ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size, ∃ x ∈ (Y ⟨l.sender, h⟩).bgpBest,
    x.network = dst ∧ Good N d asn ⟨l.sender, h⟩ x ∧ Attr x ∧
    y.asPath = #[AsSet.single (asn ⟨l.sender, h⟩)] ++ x.asPath ∧ Attr y ∧
    (y.bgp.getD {}).weight = 0 ∧ (y.bgp.getD {}).localPreference = 100 ∧ y.protocol = .bgp ∧
    (y.bgp.getD {}).originMechanism = .learned ∧
    (y.bgp.getD {}).receivedFrom = .ip l.session.remoteIp

theorem attr_comms {x : Route} (hx : Attr x) : ∃ attrs, x.bgp = some attrs ∧ attrs.communities = {} := by
  obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hx.bgp
  refine ⟨attrs, ha, ?_⟩
  have := hx.comms
  simpa [Route.communities, ha] using this

/-- **The candidates for the destination**: routes `edge0_0` originates, or routes learned
from a neighbor's best path. -/
theorem cand_dst (H : Hyps N o d asn) {v : Fin N.size} {Y : N.system.States}
    (hY : ∀ w, Inv N d asn w (Y w)) {p : BgpProcess} (hp : N.routers[v].bgp = some p)
    (hagg : p.aggregates = #[]) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
      .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    (v = o ∧ OrigOk y) ∨ Learned N d asn v Y y := by
  rcases cand_cases hc (H.ann v) hagg hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, e, he, himp⟩
  · have hxd : x.network = dst := by rw [← redistribute_network hred]; exact hyd
    rcases (hY v).2 x hx hxd with hxb | hxb
    · by_cases hvo : v = o
      · subst hvo
        exact Or.inl ⟨rfl, H.origAll x hxb hxd p hp name mech pol hnm hpol y hred⟩
      · exact absurd hxd (H.baseDst v hvo x hxb)
    · exfalso
      have hattr := ((hY v).1 x hxb hxd).2
      have hbgp : x.isBgpRoute = true := by simp [Route.isBgpRoute, hattr.bgp, hattr.gen]
      rw [redistribute_bgpRoute hbgp] at hred
      cases hred
  · right
    have L := H.links v l hl
    have h := L.lt
    let w : Fin N.size := ⟨l.sender, h⟩
    have hkw : k = N.routers[w] := by
      have : N.routers[l.sender]? = some N.routers[w] := Array.getElem?_eq_getElem h
      rw [this] at hk; cases hk; rfl
    subst hkw
    have hX : N.states Y l.sender = Y w := states_val Y w
    rw [hX] at hxs
    obtain ⟨x, hx, hex⟩ := exports_from hxs (H.rib w) L.addPath L.gen he
    have hyd' : x.network = dst := by
      rw [← (exportRoute_network hex).1, ← (importRoute_network himp).1]; exact hyd
    obtain ⟨hgood, hattr⟩ := (hY w).1 x hx hyd'
    obtain ⟨attrs, hb, hcm⟩ := attr_comms hattr
    have E := export_eq (L.std h) hb hcm L.ebgp L.mode hex
    have hnh : e.nextHopIp?.isSome = true := by simp [Route.nextHopIp?, E.nextHop]
    obtain ⟨_, I⟩ := import_eq E.bgp hnh L.ebgp L.imp himp
    refine ⟨l, hl, h, x, hx, hyd', hgood, hattr, ?_, ⟨I.bgp, ?_, ?_⟩, ?_, ?_, I.protocol, I.mech, I.recv⟩
    · rw [I.asPath, E.asPath]
      show #[AsSet.single l.session.remoteAs] ++ x.asPath = _
      rw [L.remoteAs h]
    · rw [I.communities, E.communities]
    · rw [I.generated, E.generated, hattr.gen]
    · rw [I.weight, E.weight]
    · rw [I.localPref, E.localPref]

theorem good_orig {y : Route} (H : Hyps N o d asn) (hy : OrigOk y) : Good N d asn o y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [H.dO]; exact Nat.zero_le _
  · intro k hk; rw [hy.path] at hk; simp at hk
  · intro _
    rw [hy.path, H.dO]
    rfl

theorem good_learned (H : Hyps N o d asn) {v : Fin N.size} {Y : N.system.States} {y : Route}
    (hy : Learned N d asn v Y y) : Good N d asn v y ∧ Attr y := by
  obtain ⟨l, hl, h, x, _, _, hgood, _, hpath, hattr, _⟩ := hy
  have L := H.links v l hl
  exact ⟨good_prepend N d asn hgood hpath (L.dist h) (L.shape h), hattr⟩

/-- **Updates keep the invariant.** -/
theorem inv_update (H : Hyps N o d asn) (v : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv N d asn w (Y w)) : Inv N d asn v (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, p, cands, hupd, hp, hagg, _, hc, hsel, hmain⟩ := update_parts H v Y
  rw [hupd]
  have hbest : ∀ z ∈ st.bgpBest, z ∈ cands := fun z hz => by
    apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp)
    right
    rw [← hsel]; exact hz
  refine ⟨fun z hz hzd => ?_, fun z hz hzd => ?_⟩
  · rcases cand_dst H hY hp hagg hc (hbest z hz) hzd with ⟨rfl, ho⟩ | hl
    · exact ⟨good_orig H ho, ho.attr⟩
    · exact good_learned H hl
  · rw [hmain] at hz
    have := mem_mainRib hz
    rcases Array.mem_append.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (Array.mem_filter.mp h).1

end

end FatTree.PlainProof
