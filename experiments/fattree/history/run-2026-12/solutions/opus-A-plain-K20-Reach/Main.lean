import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Dynamics

/-!
# The invariant and the stages of convergence
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Reasoning

attribute [local irreducible] FatTree.Plain.K20.network

/-! ## AS paths -/

/-- An AS path of single ASes, each at most as far from `edge0_0` as the rest of the path is
long. -/
def Good (p : AsPath) : Prop :=
  ∀ i (h : i < p.size), ∃ a, p[i] = AsSet.single a ∧ asDist a + i + 1 ≤ p.size

theorem good_empty : Good #[] := fun _ h => absurd h (by simp)

theorem good_cons {a : Nat} {p : AsPath} (hp : Good p) (ha : asDist a ≤ p.size) :
    Good (#[AsSet.single a] ++ p) := by
  intro i h
  simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at h
  cases i with
  | zero => exact ⟨a, by simp, by simp; omega⟩
  | succ i =>
    obtain ⟨b, hb, hd⟩ := hp i (by omega)
    refine ⟨b, ?_, by simp; omega⟩
    rw [Array.getElem_append_right (by simp)]
    simpa using hb

theorem good_length {p : AsPath} (hp : Good p) : p.length = p.size := by
  unfold AsPath.length
  congr 1
  apply Array.filter_eq_self.mpr
  intro s hs
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hs
  obtain ⟨a, ha, _⟩ := hp i hi
  simp [ha, AsSet.single]

theorem good_not_contains {p : AsPath} (hp : Good p) {a : Nat} (ha : p.size ≤ asDist a) :
    Bgp.AsPath.containsAs p a = false := by
  unfold Bgp.AsPath.containsAs
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i, hi, hc⟩ := Array.any_eq_true.mp h
  obtain ⟨b, hb, hd⟩ := hp i hi
  rw [hb] at hc
  simp [Bgp.AsSet.contains, AsSet.single] at hc
  subst hc
  omega

theorem good_contains_origin {p : AsPath} (hp : Good p) (hne : 0 < p.size) :
    Bgp.AsPath.containsAs p originAs = true := by
  unfold Bgp.AsPath.containsAs
  obtain ⟨b, hb, hd⟩ := hp (p.size - 1) (by omega)
  have h0 : asDist b = 0 := by omega
  have := asDist_eq_zero h0
  subst this
  apply Array.any_eq_true.mpr
  exact ⟨p.size - 1, by omega, by rw [hb]; simp [Bgp.AsSet.contains, AsSet.single]⟩

/-! ## The invariant -/

/-- The BGP routes for the destination router `j` may select. -/
def FineR (j : Nat) (y : Route) : Prop :=
  ∃ a, y.bgp = some a ∧ a.communities = {} ∧ y.generated = false ∧ Good a.asPath ∧
    dist j ≤ a.asPath.size ∧ (j = e → y.nonRouting = true ∧ a.asPath.size = 0)

def baseOf (j : Nat) : Array Route :=
  match network.routers[j]? with
  | some r => r.base
  | none => #[]

/-- The invariant of router `j`. -/
def Inv (j : Nat) (x : RouterState) : Prop :=
  (∀ y ∈ x.main, y.network = D → y ∈ baseOf j ∨ y ∈ x.bgpBest) ∧
  (∀ y ∈ x.bgpBest, y.network = D → FineR j y)

theorem inv_empty (j : Nat) : Inv j {} := by
  constructor <;> intro y hy <;> simp at hy

theorem fineR_bgpRoute {j : Nat} {y : Route} (h : FineR j y) : y.isBgpRoute = true := by
  obtain ⟨a, ha, _, hg, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem fineOrig_fineR {y : Route} (h : fineOrigB y = true) : FineR e y := by
  unfold fineOrigB at h
  split at h
  · rename_i a ha
    simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hp, hc⟩, hg⟩, hnr⟩, _⟩, _⟩ := h
    refine ⟨a, ha, hc, hg, ?_, ?_, fun _ => ⟨hnr, by simp [hp]⟩⟩
    · rw [hp]; exact good_empty
    · rw [hp]
      simp [dist_e]
  · cases h

theorem states_inv {Y : Fin network.size → RouterState} (h : ∀ k : Fin network.size, Inv k (Y k)) :
    ∀ k : Nat, Inv k (network.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact h _
  · exact inv_empty k

/-! ## One update -/

theorem step_decomp {i : Nat} {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    (hf : RouterFacts i r p) {X : Nat → RouterState} {st : RouterState}
    (h : r.step network.routers X #[] = .ok st) :
    ∃ cands, r.bgpCandidates network.routers p X (X i) (Rib.ofRoutes (X i).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X i).main) (X i).bgp cands).2 ∧
      st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  rw [hf.index] at hospf hisis hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨cands, hc, by rw [← hsel], ?_⟩
  have ho : ospfRes.2.2.2.2 = #[] := by
    simp [Router.ospfStep, hf.ospf, pure, Except.pure] at hospf
    rw [← hospf]
  have hi : isisRes.2.2 = #[] := by
    simp [Router.isisStep, hf.isis, pure, Except.pure] at hisis
    rw [← hisis]
  have hs : stat = #[] := by
    simp [Router.activeStatics, hf.statics, Router.collect, pure, Except.pure] at hstat
    rw [← hstat]
  have hg : gens = #[] := by
    simp [Router.generated, hf.generated, pure, Except.pure] at hgens
    rw [← hgens]
  rw [hmain, ho, hi, hs, hg, hp]
  have hm := hf.multipath
  simp [exposed, hm]

/-- **The candidates for the destination.** At `edge0_0` they are its own routes; elsewhere
they are imports of what neighbors select, with one more AS. All are fine. -/
theorem cand_dst {i : Nat} {r : Router} (hr : network.routers[i]? = some r) {p : BgpProcess}
    (hp : r.bgp = some p) (hf : RouterFacts i r p) {X : Nat → RouterState}
    (hX : ∀ k, Inv k (X k)) {cands : Array Route}
    (hc : r.bgpCandidates network.routers p X (X i) (Rib.ofRoutes (X i).main) #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyD : y.network = D) :
    FineR i y ∧ (i ≠ e → ∃ l ∈ r.bgpLinks, ∃ r1 ∈ (X l.sender).bgpBest, r1.network = D ∧
      ∃ a1, r1.bgp = some a1 ∧ ∃ b, y.bgp = some b ∧
        b.asPath = #[AsSet.single (asOfR l.sender)] ++ a1.asPath ∧
        b.receivedFrom = .ip l.session.remoteIp ∧ b.weight = 0 ∧ b.localPreference = 100 ∧
        y.protocol = .bgp) := by
  rcases cands_from hc hy with ⟨name, mech, pol, hname, hmech, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · have hxD : x.network = D := (redistribute_network hred).symm.trans hyD
    have hxb : x.isBgpRoute = false := by
      cases hb : x.isBgpRoute
      · rfl
      · rw [redistribute_bgpRoute hb] at hred; cases hred
    have hxbase : x ∈ r.base := by
      rcases (hX i).1 x hx hxD with h | h
      · unfold baseOf at h; rw [hr] at h; exact h
      · exact absurd (fineR_bgpRoute ((hX i).2 x h hxD)) (by simp [hxb])
    have hie : i = e := hf.base x hxbase hxD
    have hfo := hf.orig name hname pol hpol x hxbase hxD mech hmech y hred
    rw [hie]
    exact ⟨fineOrig_fineR hfo, fun h => absurd rfl h⟩
  · rw [hf.announcements] at ha; simp at ha
  · obtain ⟨k', hk', lf⟩ := hf.links l hl
    have hkk : k' = k := by rw [hk'] at hk; exact Option.some.inj hk
    subst hkk
    obtain ⟨pol, hpol, hsh⟩ := lf.exportPol
    obtain ⟨r1, hr1, hexp⟩ := exports_from hxs lf.addPath lf.krib lf.gen hx
    have heb' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using lf.ebgp
    obtain ⟨a1, ha1, hxnet, hxgen, _, _, bx, hbx, hbxp, hbxc, hbxw, hbxl⟩ :=
      export_fields hpol hsh heb' lf.sendComm lf.sendExt hexp
    obtain ⟨b, hb, hnc, hynet, hygen, _, hyproto, _, b', hb', hb'p, hb'c, hb'w, hb'l, hb'rf⟩ :=
      import_fields lf.importPol himp
    have hbb : bx = b := Option.some.inj (hbx.symm.trans hb)
    rw [hbb] at hbxp hbxc hbxw hbxl
    have hr1D : r1.network = D := by rw [← hxnet, ← hynet]; exact hyD
    obtain ⟨a1', ha1', hc1, hg1, hgood1, hd1, _⟩ := (hX l.sender).2 r1 hr1 hr1D
    have haa : a1 = a1' := Option.some.inj (ha1.symm.trans ha1')
    rw [haa] at hbxp ha1
    have hloc : l.session.reverse.localAs = asOfR l.sender := by
      simp [Bgp.Session.reverse, lf.remoteAs]
    rw [hloc] at hbxp
    have hgood : Good b.asPath := by
      rw [hbxp]; exact good_cons hgood1 (by rw [← dist_def]; exact hd1)
    have hsize : b.asPath.size = a1'.asPath.size + 1 := by rw [hbxp]; simp; omega
    by_cases hie : i = e
    · exfalso
      rw [lf.localAs, hie, asOfR_e, good_contains_origin hgood (by omega)] at hnc
      cases hnc
    · refine ⟨⟨b', hb', hb'c.trans hbxc, hygen.trans (hxgen.trans hg1), hb'p ▸ hgood, ?_,
        fun h => absurd h hie⟩, fun _ => ⟨l, hl, r1, hr1, hr1D, a1', ha1, b', hb', hb'p.trans hbxp,
        hb'rf, hb'w.trans hbxw, hb'l.trans hbxl, by simp [hyproto, lf.ebgp]⟩⟩
      rw [hb'p, hsize]
      have := lf.dist_le
      omega
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
    rw [hf.aggregates] at ha; simp at ha

theorem router_some (i : Fin network.size) : network.routers[i.val]? = some network.routers[i] := by
  simp

theorem update_eq (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

theorem inv_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) : Inv i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  have hr := router_some i
  obtain ⟨p, hp, hf⟩ := routerFacts i _ hr
  obtain ⟨cands, hc, hbest, hmain⟩ := step_decomp hp hf hst
  have hX := states_inv hY
  constructor
  · intro y hy hyD
    rw [hmain] at hy
    have := mem_mainRib hy
    rcases Array.mem_append.mp this with h | h
    · left; unfold baseOf; rw [hr]; exact h
    · right; exact (Array.mem_filter.mp h).1
  · intro y hy hyD
    rw [hbest] at hy
    exact (cand_dst hr hp hf hX hc (mem_selectBgp (Or.inr hy)) hyD).1

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem fwd_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, AllFwd (Y k)) : AllFwd (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  have hc : fwdRouterB network.routers[i] = true := by
    have := fwd_ok
    simp only [Array.all_eq_true'] at this
    exact this _ (Array.getElem_mem _)
  refine step_fwd hst hc ?_ (by simp)
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact allFwd_empty

/-- What holds of every router at every time. -/
def Pre (i : Nat) (x : RouterState) : Prop := Inv i x ∧ AllFwd x

theorem pre_always (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t (i : Fin network.size), Pre i (network.system.run ψ env network.init t i) := by
  apply System.run_invariant_adm network.system (Quiet network) (fun i x => Pre i x)
  · intro i; exact ⟨inv_empty i, allFwd_empty⟩
  · intro i Y x hx hY
    unfold Quiet at hx
    subst hx
    exact ⟨inv_update i Y fun k => (hY k).1, fwd_update i Y fun k => (hY k).2⟩
  · exact henv

/-! ## Stages -/

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem states_of {k : Nat} {r : Router} (hk : network.routers[k]? = some r)
    (Y : Fin network.size → RouterState) :
    ∃ h : k < network.size, network.states Y k = Y ⟨k, h⟩ := by
  have h : k < network.size := (Array.getElem?_eq_some_iff.mp hk).1
  refine ⟨h, ?_⟩
  unfold Network.states
  rw [dif_pos h]

theorem states_self (i : Fin network.size) (Y : Fin network.size → RouterState) :
    network.states Y i.val = Y i := by
  unfold Network.states
  rw [dif_pos i.isLt]

/-- What every router holds once it has updated: its links' next hops resolve, and
`edge0_0` holds its connected route for the destination. -/
def Res (i : Nat) (x : RouterState) : Prop :=
  (∀ r, network.routers[i]? = some r → ∀ l ∈ r.bgpLinks,
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (i = e → ∃ x0 ∈ x.main, x0 ∈ baseOf e ∧ x0.network = D ∧ x0.nonRouting = false)

theorem res_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Pre k (Y k)) : Res i (network.system.update i Y #[]) := by
  have hfwd := fwd_update i Y fun k => (hY k).2
  have hinv := inv_update i Y fun k => (hY k).1
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq] at hfwd hinv ⊢
  have hr := router_some i
  obtain ⟨p, hp, hf⟩ := routerFacts i _ hr
  obtain ⟨cands, hc, hbest, hmain⟩ := step_decomp hp hf hst
  constructor
  · intro r' hr' l hl
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    obtain ⟨k, hk, lf⟩ := hf.links l hl
    obtain ⟨b, hb, hbn, hbnr⟩ := lf.connected
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
      (rs := network.routers[i].base ++ st.bgpBest.filter (!·.nonRouting))
      ⟨b, Array.mem_append_left _ hb, rfl, hbnr⟩
    have hyf : y.nonForwarding = false := hfwd.tables.1 y (hmain ▸ hy)
    rw [hmain]
    exact resolvable_mainRib hy hyf b.network.len.isLt (hyn.trans hbn)
  · intro hie
    obtain ⟨r0, p0, pol, hr0, hp0, hpol, ⟨x0, hx0, hx0D, hx0n⟩, _⟩ := originFacts
    have hr0' : network.routers[i.val]? = some r0 := by rw [hie]; exact hr0
    rw [hr] at hr0'
    obtain rfl := Option.some.inj hr0'
    obtain ⟨y, hy, hyD⟩ := mainRib_nonempty
      (rs := network.routers[i].base ++ st.bgpBest.filter (!·.nonRouting))
      ⟨x0, Array.mem_append_left _ hx0, hx0D, hx0n⟩
    rw [← hmain] at hy
    have hynr : y.nonRouting = false := mainRib_nonRouting (hmain ▸ hy)
    rcases hinv.1 y hy hyD with h | h
    · refine ⟨y, hy, ?_, hyD, hynr⟩
      rw [← hie]; exact h
    · obtain ⟨_, _, _, _, _, _, h2⟩ := hinv.2 y h hyD
      rw [(h2 hie).1] at hynr
      cases hynr

/-- Routers at distance `d` select a route for the destination, and every route they select
for it has an AS path of length `d`. -/
def Stage (d : Nat) (i : Nat) (x : RouterState) : Prop :=
  dist i = d → (∃ y ∈ x.bgpBest, y.network = D) ∧ ∀ y ∈ x.bgpBest, y.network = D → y.asPath.size = d

theorem asPath_of {y : Route} {a : BgpAttrs} (h : y.bgp = some a) : y.asPath = a.asPath := by
  simp [Route.asPath, h]

theorem stage0_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Pre k (Y k)) (hres : ∀ k : Fin network.size, Res k (Y k)) :
    Stage 0 i (network.system.update i Y #[]) := by
  have hinv := inv_update i Y fun k => (hY k).1
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq] at hinv ⊢
  have hr := router_some i
  obtain ⟨p, hp, hf⟩ := routerFacts i _ hr
  obtain ⟨cands, hc, hbest, hmain⟩ := step_decomp hp hf hst
  intro hd0
  have hie : i.val = e := hf.dist_zero.mp hd0
  refine ⟨?_, ?_⟩
  · obtain ⟨r0, p0, pol, hr0, hp0, hpol, _, hred⟩ := originFacts
    have hr0' : network.routers[i.val]? = some r0 := by rw [hie]; exact hr0
    rw [hr] at hr0'
    obtain rfl := Option.some.inj hr0'
    rw [hp] at hp0
    obtain rfl := Option.some.inj hp0
    obtain ⟨x0, hx0, hx0b, hx0D, hx0n⟩ := (hres i).2 hie
    rw [← states_self i Y] at hx0
    have hx0b' : x0 ∈ network.routers[i].base := by
      unfold baseOf at hx0b; rw [hr0] at hx0b; exact hx0b
    obtain ⟨y0, hy0⟩ := hred x0 hx0b' hx0D hx0n
    obtain ⟨c, hcm, hcn⟩ := cands_originated hc hf.rib hpol hx0 hy0
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (network.states Y i).main) (old := (network.states Y i).bgp) hcm
    refine ⟨b, hbest ▸ hb, ?_⟩
    rw [hbn, hcn, redistribute_network hy0, hx0D]
  · intro y hy hyD
    obtain ⟨a, ha, _, _, _, _, h2⟩ := hinv.2 y hy hyD
    rw [asPath_of ha, (h2 hie).2]

theorem prefCmp_lt {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc) (hs : s.bgp = some bs)
    (hw : bc.weight = bs.weight) (hl : bc.localPreference = bs.localPreference)
    (hp : c.protocol = s.protocol) (hlt : bs.asPath.length < bc.asPath.length) :
    Bgp.prefCmp c s = -1 ∧ Bgp.prefCmp s c = 1 := by
  have h1 : ¬ bc.asPath.length < bs.asPath.length := by omega
  simp [Bgp.prefCmp, hc, hs, hw, hl, hp, Bgp.cmpHigher, Bgp.cmpLower, hlt, h1]

theorem stageS_update (d : Nat) (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Pre k (Y k)) (hres : ∀ k : Fin network.size, Res k (Y k))
    (hst : ∀ k : Fin network.size, Stage d k (Y k)) :
    Stage (d + 1) i (network.system.update i Y #[]) := by
  obtain ⟨st, hst', heq⟩ := update_eq i Y
  rw [heq]
  have hr := router_some i
  obtain ⟨p, hp, hf⟩ := routerFacts i _ hr
  obtain ⟨cands, hc, hbest, hmain⟩ := step_decomp hp hf hst'
  intro hd
  have hie : i.val ≠ e := fun h => by have := hf.dist_zero.mpr h; omega
  have hX := states_inv (fun k => (hY k).1)
  -- A neighbor one hop closer.
  obtain ⟨l, hl, hld⟩ := hf.closer (by omega)
  obtain ⟨k, hk, lf⟩ := hf.links l hl
  obtain ⟨hks, hXk⟩ := states_of hk Y
  obtain ⟨⟨r0, hr0, hr0D⟩, hsz⟩ := hst ⟨l.sender, hks⟩ (by show dist l.sender = d; omega)
  rw [← hXk] at hr0 hsz
  obtain ⟨a0, ha0, hc0, _, hgood0, hd0, _⟩ := (hX l.sender).2 r0 hr0 hr0D
  -- It sends its route, which the router imports.
  obtain ⟨pol, hpol, hsh⟩ := lf.exportPol
  have heb' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using lf.ebgp
  obtain ⟨x, hexp⟩ := export_some hpol hsh heb' lf.mode ha0 hc0
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨pk, hpk⟩ : ∃ pk, k.bgp = some pk := Option.isSome_iff_exists.mp lf.kbgp
  have hx := exports_mem' hxs hpk lf.addPath lf.inactive hr0 hexp
  obtain ⟨a0', ha0', hxnet, _, hxnh, _, bx, hbx, hbxp, _, _, _⟩ :=
    export_fields hpol hsh heb' lf.sendComm lf.sendExt hexp
  have haa : a0' = a0 := Option.some.inj (ha0'.symm.trans ha0)
  rw [haa] at hbxp
  have hloc : l.session.reverse.localAs = asOfR l.sender := by
    simp [Bgp.Session.reverse, lf.remoteAs]
  rw [hloc] at hbxp
  have hgood : Good bx.asPath := by
    rw [hbxp]; exact good_cons hgood0 (by rw [← dist_def]; exact hd0)
  have hsz0 : a0.asPath.size = d := by rw [← asPath_of ha0]; exact hsz r0 hr0 hr0D
  have hsize : bx.asPath.size = d + 1 := by rw [hbxp]; simp; omega
  have hnc : Bgp.AsPath.containsAs bx.asPath l.session.localAs = false := by
    rw [lf.localAs]; exact good_not_contains hgood (by rw [hsize, ← dist_def]; omega)
  have hnh : x.nextHopIp? = some l.session.remoteIp := by
    simp [Route.nextHopIp?, hxnh, Bgp.Session.reverse]
  obtain ⟨z, hz⟩ := import_some (c := network.routers[i].config) lf.importPol hbx hnc hnh
  obtain ⟨bz, hbz, _, hznet, _, _, _, ⟨nh, hnh', hznh⟩, bz', hbz', _, _, _, _, hzrf⟩ :=
    import_fields lf.importPol hz
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y i).main) z = true := by
    rw [hnh] at hnh'
    obtain rfl := Option.some.inj hnh'
    simp only [resolvedIn, hznh]
    rw [states_self]
    simp [(hres i).1 _ hr l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs x hx z hz hres'
  have hyD : y.network = D := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hznet, hxnet, hr0D]
  -- That candidate has a path of length `d + 1`.
  obtain ⟨_, hy2⟩ := cand_dst hr hp hf hX hc hy hyD
  obtain ⟨l', hl', r1, hr1, hr1D, a1, ha1, b, hb, hbp, hbrf, _, _, _⟩ := hy2 hie
  have hrf : l'.session.remoteIp = l.session.remoteIp := by
    have := congrArg (fun q => q.2.1) hyk
    simp [sourceKey, hb, hbz', hzrf, hbrf] at this
    exact this
  have hsame := lf.unique l' hl' hrf
  rw [hsame] at hr1
  have hsz1 : a1.asPath.size = d := by rw [← asPath_of ha1]; exact hsz r1 hr1 hr1D
  have hyS : y.asPath.size = d + 1 := by rw [asPath_of hb, hbp]; simp; omega
  -- Candidates with longer paths lose.
  have hdom : ∀ c ∈ cands, c.network = D → ¬ c.asPath.size = d + 1 → ∀ s ∈ cands,
      s.network = D → s.asPath.size = d + 1 → ∀ igp arr,
      Bgp.comparePreference (Bgp.ribSettings p) igp arr c s < 0 ∧
        Bgp.comparePreference (Bgp.ribSettings p) igp arr s c > 0 := by
    intro c hc' hcD hcS s hs' hsD hsS igp arr
    obtain ⟨⟨ac, hac, _, _, hgc, hdc, _⟩, hc2⟩ := cand_dst hr hp hf hX hc hc' hcD
    obtain ⟨⟨as, has, _, _, hgs, _, _⟩, hs2⟩ := cand_dst hr hp hf hX hc hs' hsD
    obtain ⟨_, _, _, _, _, _, _, bc, hbc, _, _, hbcw, hbcl, hcproto⟩ := hc2 hie
    obtain ⟨_, _, _, _, _, _, _, bs, hbs, _, _, hbsw, hbsl, hsproto⟩ := hs2 hie
    have e1 : bc = ac := Option.some.inj (hbc.symm.trans hac)
    have e2 : bs = as := Option.some.inj (hbs.symm.trans has)
    subst e1 e2
    rw [asPath_of hac] at hcS
    rw [asPath_of has] at hsS
    have hlt : bs.asPath.length < bc.asPath.length := by
      rw [good_length hgc, good_length hgs]; omega
    obtain ⟨h1, h2⟩ := prefCmp_lt hbc hbs (hbcw.trans hbsw.symm) (hbcl.trans hbsl.symm)
      (hcproto.trans hsproto.symm) hlt
    have htie := hf.tie
    rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ (by simp [Bgp.ribSettings, htie]) (by rw [h1]; decide),
      Bgp.comparePreference_eq_prefCmp _ _ _ _ _ (by simp [Bgp.ribSettings, htie]) (by rw [h2]; decide),
      h1, h2]
    decide
  refine ⟨?_, ?_⟩
  · obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (network.states Y i).main) (old := (network.states Y i).bgp) hy
    exact ⟨b', hbest ▸ hb', hb'n.trans hyD⟩
  · intro y' hy' hy'D
    rw [hbest] at hy'
    exact selectBgp_dominant (S := fun y => y.asPath.size = d + 1) ⟨y, hy, hyD, hyS⟩ hdom y' hy' hy'D

end FatTree.Plain.K20.Proof
