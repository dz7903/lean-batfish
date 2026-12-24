import experiments.fattree.runs.trial.Update

/-!
# The converged predicates and what updates establish
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Reasoning

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

/-- The converged predicates. -/
inductive Pred
  | best
  | conn
  | res (u : Nat)
  deriving DecidableEq, Repr

/-- The AS-path length of a BGP route. -/
abbrev plen (r : Route) : Nat := (r.bgp.getD {}).asPath.length

def Q (v : Fin network.size) : Pred → RouterState → Prop
  | .best, s => (∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ plen r ≤ (locOf v).depth) ∧
      ∀ r ∈ s.bgpBest, r.network = FatTree.dst → plen r ≤ (locOf v).depth
  | .conn, s => c0 ∈ s.main
  | .res u, s => ∀ l ∈ network.routers[v].bgpLinks, l.sender = u →
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true

theorem update_ok' (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network stepCheck_true v Y #[] (by simp)

/-- A connected route of distance and metric 0 is in the main RIB after any update. -/
theorem base_in_main {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st) {b : Route}
    (hb : b ∈ network.routers[v].base) (hnr : b.nonRouting = false) (ha : b.admin = 0)
    (hm : b.metric = 0) : b ∈ st.main := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_struct h
  rw [hmain]
  exact mem_mainRib_of_min (Array.mem_append_left _ hb) hnr ha hm

theorem root_conn (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network o x) :
    Q o .conn (network.system.update o Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok' o Y
  rw [heq]
  exact base_in_main hst oFacts.mem oFacts.nonRouting oFacts.admin oFacts.metric

theorem root_res (v : Fin network.size) (u : Nat) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) : Q v (.res u) (network.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok' v Y
  rw [heq]
  intro l hl _
  have F := linkFacts hl
  have hres := F.res
  unfold resOk at hres
  rw [getElem!_eq] at hres
  obtain ⟨b, hb, hbok⟩ := Array.any_eq_true'.mp hres
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbok
  obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩ := hbok
  have hbm := base_in_main hst hb hnr ha hm
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_struct hst
  rw [hmain] at hbm ⊢
  exact resolvable_mainRib hbm hnf b.network.len.isLt hnet


theorem origins_spec {y : Route} (hy : y ∈ origins) :
    ∃ p name mech pol, network.routers[o].bgp = some p ∧
      (name, mech) ∈ bgpOrigination network.routers[o].config p ∧
      name.bind network.routers[o].config.routingPolicies.find? = some pol ∧
      Bgp.redistribute network.routers[o].config p pol mech c0 = .ok (some y) := by
  have hr : network.routers[oi]! = network.routers[o] := getElem!_eq o
  unfold origins at hy
  rw [hr] at hy
  split at hy
  · simp at hy
  · rename_i p hp
    obtain ⟨⟨name, mech⟩, hnm, hy⟩ := List.mem_filterMap.mp hy
    dsimp only at hy
    cases hpol : name.bind network.routers[o.val].config.routingPolicies.find? with
    | none => simp [hpol] at hy
    | some pol =>
      simp only [Fin.getElem_fin] at hy hpol
      simp only [hpol] at hy
      cases hr2 : Bgp.redistribute network.routers[o.val].config p pol mech c0 with
      | error e => simp [hr2] at hy
      | ok res =>
        cases res with
        | none => simp [hr2] at hy
        | some y' =>
          simp only [hr2, Option.some.injEq] at hy
          subst hy
          exact ⟨p, name, mech, pol, hp, hnm, hpol, hr2⟩

theorem good_o_plen {r : Route} (h : Good o r) : plen r = 0 := by
  unfold Good at h
  rw [if_pos rfl] at h
  have := oFacts.allOk r h
  simp only [originOk, Bool.and_eq_true, beq_iff_eq] at this
  have hb : r.bgp.isSome = true := by
    cases hb : r.bgp with
    | none => have := this.2; simp [hb] at this
    | some _ => rfl
  unfold plen
  rw [asPath_getD hb, this.1.1.1.2]
  rfl

theorem root_best (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network o x)
    (hY : ∀ w, Inv w (Y w)) (hconn : Q o .conn (Y o)) :
    Q o .best (network.system.update o Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok' o Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel, _⟩ := step_struct hst
  rw [← states_eq Y o] at hc
  have hbest : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → Good o r := by
    intro r hr hrd
    have : r ∈ cands := by
      apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp)
      rw [← hsel]; exact Or.inr hr
    exact (cand_good hY hp hc this hrd).1
  have hall : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → plen r ≤ (locOf o).depth := by
    intro r hr hrd
    rw [good_o_plen (hbest r hr hrd)]
    exact Nat.zero_le _
  refine ⟨?_, hall⟩
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ oFacts.nonempty
  obtain ⟨p', name, mech, pol, hp', hnm, hpol, hred⟩ := origins_spec hy
  rw [hp] at hp'
  cases hp'
  have hc0 : c0 ∈ (network.states Y o).main := by rw [states_eq]; exact hconn
  obtain ⟨c, hcm, hcn⟩ := cands_originated hc hnm hpol hc0 hred
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hcm
  have hyd : y.network = FatTree.dst := by
    have := oFacts.allOk y hy
    simp only [originOk, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.1.1
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hbd : b.network = FatTree.dst := by rw [hbn, hcn, hyd]
  exact ⟨b, hb', hbd, hall b hb' hbd⟩


theorem good_attrs {v : Fin network.size} (hvo : v ≠ o) {c : Route} (h : Good v c) :
    (c.bgp.getD {}).weight = 0 ∧ (c.bgp.getD {}).localPreference = BgpAttrs.defaultLocalPreference ∧
      c.protocol = .bgp ∧ (c.bgp.getD {}).isTrackableLocal = false ∧ c.bgp.isSome = true := by
  unfold Good at h
  rw [if_neg hvo] at h
  obtain ⟨hs, _, hw, hlp, _, hp, hm⟩ := h
  exact ⟨hw, hlp, hp, by simp [BgpAttrs.isTrackableLocal, hm], hs⟩

theorem prefCmp_lt {v : Fin network.size} (hvo : v ≠ o) {c s : Route} (hc : Good v c)
    (hs : Good v s) (hlt : plen s < plen c) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  obtain ⟨cw, clp, cp, _, _⟩ := good_attrs hvo hc
  obtain ⟨sw, slp, sp, _, _⟩ := good_attrs hvo hs
  unfold plen at hlt
  unfold Bgp.prefCmp
  simp only [cw, clp, cp, sw, slp, sp]
  have h1 : Bgp.cmpLower (c.bgp.getD {}).asPath.length (s.bgp.getD {}).asPath.length = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlt]
  have h2 : Bgp.cmpLower (s.bgp.getD {}).asPath.length (c.bgp.getD {}).asPath.length = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)]
  rw [h1, h2]
  simp [Bgp.cmpHigher]


theorem plen_walk {v : Fin network.size} {r : Route} (h : Good v r) (hb : r.bgp.isSome = true) :
    ∃ ls, pathLocs r.asPath = some ls ∧ goodWalk (ls ++ [locOf v]) = true ∧ plen r = ls.length := by
  obtain ⟨ls, hls, hw⟩ := good_walk h
  exact ⟨ls, hls, hw, by unfold plen; rw [asPath_getD hb, pathLocs_length hls]⟩

/-- **A CB-edge**: `v` learns a short route from its neighbor `u`, one step nearer `edge0_0`. -/
theorem edge_best {v u : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hd : (locOf v).depth = (locOf u).depth + 1)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hu : Q u .best (Y u)) (hres : Q v (.res u.val) (Y v)) :
    Q v .best (network.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok' v Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel, _⟩ := step_struct hst
  have hc' := hc
  rw [← states_eq Y v] at hc'
  have F := linkFacts hl
  have hvo : v ≠ o := by
    intro h; subst h; rw [locOf_o] at hd; simp [Loc.depth] at hd
  have huk : network.routers[l.sender]! = network.routers[u] := by rw [hlu]; exact getElem!_eq u
  -- the route `u` sends
  obtain ⟨⟨r, hr, hrd, hrl⟩, hu2⟩ := hu
  have hgr := (hY u).1 r (Or.inr hr) hrd
  obtain ⟨attrs, hrb, hna, hne, hpr⟩ := good_exportable hgr
  obtain ⟨ls, hls, hw, hlen⟩ := plen_walk hgr (by simp [hrb])
  have hstd := F.std
  rw [huk] at hstd
  obtain ⟨pol, common, cp, hpol, hstdp, hcf, hcp⟩ := stdOk_spec hstd
  obtain ⟨x', hx'⟩ := export_some (s := l.session.reverse) hrb F.ebgp F.mode hna hne hpr hpol hstdp hcf hcp
  obtain ⟨xn, xp, xb, _, _, _, xnh, _⟩ :=
    export_spec hx' (facts u).keepsPath F.ebgp F.sc F.se
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hlu]; exact states_eq Y u
  rw [hsu] at hxs
  obtain ⟨pu, hpu, _⟩ := (facts u).bgp
  have hxm : x' ∈ xs := exports_mem' hxs hpu F.addp F.advi hr hx'
  -- `v` imports it
  obtain ⟨xattrs, hxa⟩ := Option.isSome_iff_exists.mp xb
  have hnc : Bgp.AsPath.containsAs xattrs.asPath l.session.localAs = false := by
    have hxpa : xattrs.asPath = x'.asPath := by simp [Route.asPath, hxa]
    rw [hxpa, xp]
    cases hcon : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ r.asPath)
      l.session.localAs with
    | false => rfl
    | true =>
      exfalso
      rcases containsAs_append hcon with h | h
      · have := single_contains h
        have h1 := F.asl
        have h2 := F.asr
        rw [this, h2, hlu] at h1
        have := Option.some.inj h1
        rw [this] at hd
        omega
      · obtain ⟨y, hy, hya⟩ := pathLocs_contains hls h
        rw [F.asl] at hya
        have := Option.some.inj hya
        subst this
        have := walk_depth_lt hw (by rw [← hlen]; exact hrl) _ hy
        omega
  have hnh : x'.nextHopIp? = some l.session.remoteIp := by
    rw [Route.nextHopIp?, xnh]; rfl
  obtain ⟨z, hz⟩ := import_some (c := network.routers[v].config) F.imp hxa hnc hnh
  obtain ⟨zn, _, _, zb, _, _, _, _, _, zrf, _, ip, hip, znh⟩ := import_spec hz F.imp F.ebgp
  rw [hnh] at hip
  cases hip
  have hresolved : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [znh]
    simp [hres l hl hlu]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hsu]; exact hxs) x' hxm z hz
    hresolved
  have hyd : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, zn, xn, hrd]
  obtain ⟨hgy, hy2⟩ := cand_good hY hp hc' hy hyd
  obtain ⟨l', hl', hl'lt, r', hr', hr'd, hylen, hyrf⟩ := hy2 hvo
  have hl'u : l'.sender = l.sender := by
    apply F.uniq l' hl'
    have := congrArg (fun k => k.2.1) hyk
    simp only [sourceKey] at this
    obtain ⟨_, _, _, _, ybs⟩ := good_attrs hvo hgy
    obtain ⟨ya, hya⟩ := Option.isSome_iff_exists.mp ybs
    obtain ⟨za, hza⟩ := Option.isSome_iff_exists.mp zb
    simp only [hya, hza, Option.map_some, Option.some.injEq] at this
    simp only [hya, Option.getD_some] at hyrf
    simp only [hza, Option.getD_some] at zrf
    rw [hyrf, zrf] at this
    exact ReceivedFrom.ip.inj this
  have hfu : (⟨l'.sender, hl'lt⟩ : Fin network.size) = u := Fin.ext (by show l'.sender = u.val; rw [hl'u, hlu])
  rw [hfu] at hr'
  have hyS : plen y ≤ (locOf v).depth := by
    have := hu2 r' hr' hr'd
    unfold plen at this ⊢
    omega
  -- dominance
  have hsel2 : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    have := congrArg Prod.snd hsel
    simpa using this
  have hall : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → plen b ≤ (locOf v).depth := by
    rw [hsel2]
    refine selectBgp_dominant (S := fun c => plen c ≤ (locOf v).depth) ⟨y, hy, hyd, hyS⟩ ?_
    intro c hcm hcd hcS s hsm hsd hsS igp arr
    have hgc := (cand_good hY hp hc' hcm hcd).1
    have hgs := (cand_good hY hp hc' hsm hsd).1
    have hlt : plen s < plen c := by omega
    obtain ⟨h1, h2⟩ := prefCmp_lt hvo hgc hgs hlt
    exact Bgp.beats_of_prefCmp _ (good_attrs hvo hgs).2.2.2.1 (good_attrs hvo hgc).2.2.2.1 h1 h2 igp arr
  refine ⟨?_, hall⟩
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hsel2] at hb
  have hbd : b.network = FatTree.dst := by rw [hbn, hyd]
  exact ⟨b, hb, hbd, hall b hb hbd⟩

end FatTree.Plain.K12.Sol
