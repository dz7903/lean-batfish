import experiments.fattree.runs.trial.Paths
import experiments.fattree.runs.trial.Cands

/-!
# The invariant, and what one update does
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Reasoning

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

/-- A route for the destination that router `v` may hold. -/
def Good (v : Fin network.size) (r : Route) : Prop :=
  if v = o then r ∈ origins
  else r.bgp.isSome = true ∧
    (∃ ls, pathLocs r.asPath = some ls ∧ goodWalk (ls ++ [locOf v]) = true) ∧
    (r.bgp.getD {}).weight = 0 ∧
    (r.bgp.getD {}).localPreference = BgpAttrs.defaultLocalPreference ∧
    (r.bgp.getD {}).communities = Bgp.dropNonTransitive {} ∧ r.protocol = .bgp ∧
    (r.bgp.getD {}).originMechanism = .learned

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (s : RouterState) : Prop :=
  (∀ r, (r ∈ s.bgp ∨ r ∈ s.bgpBest) → r.network = FatTree.dst → Good v r) ∧
  (v = o → ∀ r ∈ s.main, r.network = FatTree.dst → r = c0)

theorem stepCheck_true : network.stepCheck = true := by native_decide

theorem comm_ok : (Bgp.dropNonTransitive {}).contains Bgp.noAdvertise = false ∧
    (Bgp.dropNonTransitive {}).contains Bgp.noExport = false := by native_decide

theorem locOf_o : locOf o = .O := by simp [locOf, o]

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem asPath_getD {r : Route} (h : r.bgp.isSome = true) : (r.bgp.getD {}).asPath = r.asPath := by
  cases hb : r.bgp with
  | none => rw [hb] at h; cases h
  | some a => simp [Route.asPath, hb]

theorem good_walk {v : Fin network.size} {r : Route} (h : Good v r) :
    ∃ ls, pathLocs r.asPath = some ls ∧ goodWalk (ls ++ [locOf v]) = true := by
  unfold Good at h
  split at h
  · rename_i hv
    subst hv
    have := oFacts.allOk r h
    simp only [originOk, Bool.and_eq_true, beq_iff_eq] at this
    refine ⟨[], ?_, ?_⟩
    · rw [this.1.1.1.2]; exact pathLocs_empty
    · rw [locOf_o]; rfl
  · exact h.2.1

/-- What a router needs of a best path to export it. -/
theorem good_exportable {v : Fin network.size} {r : Route} (h : Good v r) :
    ∃ attrs, r.bgp = some attrs ∧ attrs.communities.contains Bgp.noAdvertise = false ∧
      attrs.communities.contains Bgp.noExport = false ∧ r.protocol ≠ .ibgp := by
  unfold Good at h
  split at h
  · have := oFacts.allOk r h
    simp only [originOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hp⟩, hb⟩ := this
    split at hb
    · rename_i a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      exact ⟨a, ha, hb.1, hb.2, hp⟩
    · cases hb
  · obtain ⟨hs, _, _, _, hc, hp, _⟩ := h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨a, ha, ?_, ?_, by rw [hp]; decide⟩
    · have : a.communities = Bgp.dropNonTransitive {} := by simpa [ha] using hc
      rw [this]; exact comm_ok.1
    · have : a.communities = Bgp.dropNonTransitive {} := by simpa [ha] using hc
      rw [this]; exact comm_ok.2

theorem containsAs_append {s : AsSet} {P : AsPath} {a : Nat}
    (h : Bgp.AsPath.containsAs (#[s] ++ P) a = true) :
    Bgp.AsSet.contains s a = true ∨ Bgp.AsPath.containsAs P a = true := by
  unfold Bgp.AsPath.containsAs at h ⊢
  simpa [Array.any_append] using h

theorem containsAs_append_of {s : AsSet} {P : AsPath} {a : Nat}
    (h : Bgp.AsPath.containsAs P a = true) : Bgp.AsPath.containsAs (#[s] ++ P) a = true := by
  unfold Bgp.AsPath.containsAs at h ⊢
  simp [Array.any_append, h]

theorem single_contains {a b : Nat} (h : Bgp.AsSet.contains (AsSet.single a) b = true) : b = a := by
  simp [Bgp.AsSet.contains, AsSet.single] at h
  exact h

/-- **A route learned over a session**, from a router that holds a good route. -/
theorem learned_good {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {r : Route} (hr : Good ⟨l.sender, (linkFacts hl).sender_lt⟩ r) {x : Route}
    (hx : Bgp.exportRoute network.routers[l.sender]!.config l.session.reverse r = .ok (some x))
    {y : Route} (hy : Bgp.importRoute network.routers[v].config l.session x = .ok (some y)) :
    v ≠ o ∧ Good v y ∧ y.network = r.network ∧
      (y.bgp.getD {}).asPath.length = (r.bgp.getD {}).asPath.length + 1 ∧
      (y.bgp.getD {}).receivedFrom = .ip l.session.remoteIp := by
  have F := linkFacts hl
  generalize hk : (⟨l.sender, F.sender_lt⟩ : Fin network.size) = k at hr
  have hkv : k.val = l.sender := by rw [← hk]
  have hkc : network.routers[l.sender]! = network.routers[k] := by rw [← getElem!_eq k, hkv]
  rw [hkc] at hx
  obtain ⟨xn, xp, xb, xw, xlp, xpr, xnh, xc⟩ :=
    export_spec hx (facts k).keepsPath F.ebgp F.sc F.se
  obtain ⟨yn, yp, ync, yb, yw, ylp, yc, ypr, ym, yrf, _, _⟩ := import_spec hy F.imp F.ebgp
  obtain ⟨ls, hls, hw⟩ := good_walk hr
  have hxl : pathLocs x.asPath = some (ls ++ [locOf k]) := by
    rw [xp]; exact pathLocs_prepend hls (by rw [hkv]; exact F.asr)
  have hrb : r.bgp.isSome = true := by
    obtain ⟨a, ha, _⟩ := good_exportable hr; simp [ha]
  have hvo : v ≠ o := by
    intro hvo
    subst hvo
    have hko : locOf k ≠ .O := by
      intro h
      exact F.sender_ne (by rw [← hkv]; exact locOf_O h)
    have hO := goodWalk_head hw hko
    have hc := pathLocs_O hls hO
    have hla : l.session.localAs = asO := asLoc_O (by rw [F.asl, locOf_o])
    rw [xp, hla] at ync
    rw [containsAs_append_of hc] at ync
    cases ync
  refine ⟨hvo, ?_, by rw [yn, xn], ?_, by simpa using yrf⟩
  · unfold Good
    rw [if_neg hvo]
    refine ⟨yb, ⟨ls ++ [locOf k], by rw [yp]; exact hxl, goodWalk_snoc hw (by rw [hkv]; exact F.adj)⟩, ?_, ?_, ?_, ypr, ym⟩
    · rw [yw, xw]
    · rw [ylp, xlp]
    · rw [yc, xc]
  · rw [asPath_getD yb, asPath_getD hrb, yp, pathLocs_length hxl, pathLocs_length hls]
    simp


theorem redistribute_accepts {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y))
    (hs : (accCall c policyFuel pol).safe = true) :
    (accCall c policyFuel pol).accepted.holds x.network := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · rename_i hacc
      have hb := accepts_bound ho hacc
      dsimp only at hb
      exact hb hs
    · cases h

theorem routers_get? {i : Nat} (hi : i < network.size) {k : Router}
    (h : network.routers[i]? = some k) : k = network.routers[(⟨i, hi⟩ : Fin network.size)] := by
  rw [Array.getElem?_eq_getElem hi] at h
  exact (Option.some.inj h).symm

/-- **The candidates** of a router's BGP RIB for the destination are good. -/
theorem cand_good {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p (network.states Y)
      (network.states Y v) oldMain #[] = .ok cands) {c : Route} (hc : c ∈ cands)
    (hcd : c.network = FatTree.dst) :
    Good v c ∧ (v ≠ o → ∃ l ∈ network.routers[v].bgpLinks, ∃ hl : l.sender < network.size,
      ∃ r ∈ (Y ⟨l.sender, hl⟩).bgpBest, r.network = FatTree.dst ∧
        (c.bgp.getD {}).asPath.length = (r.bgp.getD {}).asPath.length + 1 ∧
        (c.bgp.getD {}).receivedFrom = .ip l.session.remoteIp) := by
  rcases cands_from h hc with ⟨name, mech, pol, hnm, hpol, x, hx, hy⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, x, hx, hy⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · have hxn : x.network = FatTree.dst := by rw [← redistribute_network hy, hcd]
    by_cases hvo : v = o
    · subst hvo
      rw [states_eq] at hx
      have hx0 := (hY o).2 rfl x hx hxn
      subst hx0
      refine ⟨?_, fun h => absurd rfl h⟩
      unfold Good
      rw [if_pos rfl]
      exact mem_origins hp hnm hpol hy
    · exfalso
      obtain ⟨p', hp', _, _, hred⟩ := (facts v).bgp
      rw [hp] at hp'
      cases hp'
      have hro := hred (fun h => hvo (Fin.ext h))
      unfold redistOk at hro
      rw [List.all_eq_true] at hro
      have := hro (name, mech) hnm
      simp only [hpol] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨hsafe, hb⟩ := this
      have hh := redistribute_accepts hy hsafe
      split at hb
      · cases hb
      · rename_i rs hrs
        rw [hrs] at hh
        obtain ⟨q, hq, hqm⟩ := hh
        have := (List.all_eq_true.mp hb) q hq
        rw [hxn] at hqm
        rw [hqm] at this
        cases this
  · rw [(facts v).ann] at ha; simp at ha
  · have F := linkFacts hl
    have hk' := routers_get? F.sender_lt hk
    subst hk'
    obtain ⟨pk, hpk, _⟩ := (facts ⟨l.sender, F.sender_lt⟩).bgp
    obtain ⟨r, hr, hrx⟩ := exports_from hxs hpk F.addp (facts _).fromRib F.gen hx
    have hst : network.states Y l.sender = Y ⟨l.sender, F.sender_lt⟩ :=
      states_eq Y ⟨l.sender, F.sender_lt⟩
    rw [hst] at hr
    have hrn : r.network = FatTree.dst := by
      rw [← (exportRoute_network hrx).1, ← (import_spec hy F.imp F.ebgp).1, hcd]
    have hg := (hY _).1 r (Or.inr hr) hrn
    have hrx' : Bgp.exportRoute network.routers[l.sender]!.config l.session.reverse r =
        .ok (some x) := by
      rw [getElem!_eq ⟨l.sender, F.sender_lt⟩]; exact hrx
    obtain ⟨hvo, hgood, _, hlen, hrf⟩ := learned_good hl hg hrx' hy
    exact ⟨hgood, fun _ => ⟨l, hl, F.sender_lt, r, hr, hrn, hlen, hrf⟩⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys c hy
    obtain ⟨p', hp', hagg, _⟩ := (facts v).bgp
    rw [hp] at hp'
    cases hp'
    rw [hagg] at ha
    simp at ha


theorem index_eq (v : Fin network.size) : network.routers[v].index = v.val := (facts v).index

/-- What an update of one of these routers is made of. -/
theorem step_struct {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (h : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    ∃ p cands, network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib (network.routers[v].base ++
        (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  have F := facts v
  simp only [index_eq, states_eq] at hospf hisis hbgp hstat hgens hmain
  obtain ⟨p, hp, _⟩ := F.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hc, hsel, ?_⟩
  have F1 : network.routers[v.val].ospf = none := F.ospf
  have F2 : network.routers[v.val].isis = none := F.isis
  have F3 : network.routers[v.val].conditionalStatics = #[] := F.statics
  have F4 : network.routers[v.val].vrf.generatedRoutes = #[] := F.gens
  have h1 : ospfRes.2.2.2.2 = #[] := by
    simp [Router.ospfStep, F1, pure, Except.pure] at hospf
    rw [← hospf]
  have h2 : isisRes.2.2 = #[] := by
    simp [Router.isisStep, F2, pure, Except.pure] at hisis
    rw [← hisis]
  have h3 : stat = #[] := by
    simp [Router.activeStatics, F3, Router.collect, pure, Except.pure] at hstat
    exact hstat
  have h4 : gens = #[] := by
    simp [Router.generated, F4, pure, Except.pure] at hgens
    exact hgens
  rw [hmain, h1, h2, h3, h4, hp]
  simp

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input) :
    network.system.update v Y x = network.routers[v].update network.routers (network.states Y) x :=
  rfl

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  rw [update_eq]
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_struct hst
    rw [← states_eq Y v] at hc
    have hmem : ∀ r, (r ∈ st.bgp ∨ r ∈ st.bgpBest) → r ∈ cands := by
      intro r hr
      apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp)
      rw [← hsel]
      exact hr
    refine ⟨fun r hr hrd => (cand_good hY hp hc (hmem r hr) hrd).1, ?_⟩
    intro hvo r hr hrd
    rw [hmain] at hr
    have hr := mem_mainRib hr
    rcases Array.mem_append.mp hr with hb | he
    · subst hvo
      exact oFacts.base r hb hrd
    · obtain ⟨he, hnr⟩ := Array.mem_filter.mp he
      have hg := (cand_good hY hp hc (hmem r (mem_exposed he)) hrd).1
      unfold Good at hg
      rw [if_pos hvo] at hg
      have := oFacts.allOk r hg
      simp only [originOk, Bool.and_eq_true] at this
      rw [this.1.1.2] at hnr
      cases hnr
  · rw [index_eq, states_eq]
    exact hY v

end FatTree.Plain.K12.Sol
