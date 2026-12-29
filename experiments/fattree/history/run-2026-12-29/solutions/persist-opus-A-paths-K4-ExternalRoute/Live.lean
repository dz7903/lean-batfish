import experiments.fattree.runs.trial.Facts

/-!
# Liveness: a router that reads a neighbor with a route gets one
-/

namespace FT

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Reasoning

theorem stepCheck_true : N.stepCheck = true := by
  have := extraOK_true; simp only [extraOK, Bool.and_eq_true] at this; exact this.1.1.1.1

theorem routerExtra_of (i : Fin N.size) : routerExtra i.val = true := by
  have := extraOK_true
  simp only [extraOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  exact this.1.1.1.2 i.val (by have := N_size; have := i.isLt; omega)

theorem netLive_of {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) : netLive t = true := by
  have := liveOK_true
  simp only [List.all_eq_true, List.mem_range] at this
  have := this (t - 1) (by omega)
  rwa [show t - 1 + 1 = t by omega] at this

/-! ## Resolution after an update -/

def Res (i : Fin N.size) (x : RouterState) : Prop :=
  (∀ l ∈ N.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ e ∈ N.routers[i].externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1 = true)

theorem res_of_base {r : Router} {main : Array Route} {rest : Array Route} (hmain : main = mainRib (r.base ++ rest))
    (hfwd : Every Fwd main) {ip : Ip} (hb : baseHas r ip = true) :
    Bgp.resolvable (Rib.ofRoutes main) ip = true := by
  simp only [baseHas, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨j, hj, hnr, hnet⟩ := hb
  have hbm : r.base[j] ∈ r.base := Array.getElem_mem hj
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨r.base[j], Array.mem_append_left _ hbm, rfl, hnr⟩
  rw [← hmain] at hy
  have hf : y.nonForwarding = false := hfwd y hy
  rw [hmain] at hy ⊢
  exact resolvable_mainRib hy hf (len := r.base[j].network.len.val) (Fin.isLt _) (by rw [hyn]; exact hnet)

theorem res_of_step {i : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[i].step N.routers X x = .ok st) (hfwd : AllFwd st) : Res i st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  simp only [Array.append_assoc] at hmain
  have hx := routerExtra_of i
  simp only [routerExtra, Bool.and_eq_true, Array.all_eq_true'] at hx
  have e : N.routers[i.val]! = N.routers[i] := by simp
  rw [e] at hx
  obtain ⟨⟨⟨_, hl⟩, he⟩, _⟩ := hx
  have hf := (AllFwd.tables hfwd).1
  refine ⟨fun l hl' => res_of_base hmain hf (hl l hl').2, fun e' he' => ?_⟩
  have := he e' he'
  exact res_of_base hmain hf this.1


/-! ## What the candidates of an update contain -/

theorem cands_ext_import {net : Array Router} {r : Router} {bp : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net bp X old oldMain input = .ok cands) {a : Ip × Route} (ha : a ∈ input)
    {e : Ip × Bgp.Session} (he : r.externalPeers.find? (·.1 == a.1) = some e) :
    ∃ oz, Bgp.importRoute r.config e.2 a.2 = .ok oz := by
  unfold Router.bgpCandidates at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hext, _⟩ := bind_ok h
  obtain ⟨zs, hzs⟩ := collect_each hext (Array.mem_toList_iff.mpr ha)
  obtain ⟨ip, x⟩ := a
  obtain ⟨ip', s⟩ := e
  simp only at he hzs
  rw [he] at hzs
  simp only [bind, Except.bind] at hzs
  split at hzs
  · cases hzs
  · rename_i oz hoz; exact ⟨oz, hoz⟩

theorem cands_recv_import {net : Array Router} {r : Router} {bp : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net bp X old oldMain input = .ok cands) {l : BgpLink} (hl : l ∈ r.bgpLinks)
    {k : Router} (hk : net[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (X l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs) :
    ∃ oz, Bgp.importRoute r.config l.session x = .ok oz := by
  unfold Router.bgpCandidates at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hrecv, _⟩ := bind_ok h
  obtain ⟨zs, hzs⟩ := collect_each hrecv (Array.mem_toList_iff.mpr hl)
  simp only [hk, hxs, bind, Except.bind] at hzs
  obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hx)
  split at hws
  · cases hws
  · rename_i oz hoz; exact ⟨oz, hoz⟩

theorem exports_has {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {bp : BgpProcess} (hp : k.bgp = some bp)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route} (hr : r ∈ ks.bgpBest) :
    ∃ ox, Bgp.exportRoute k.config s r = .ok ox ∧ ∀ e, ox = some e → e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  unfold Router.exportPairs at hpairs
  simp only [hp] at hpairs
  obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
  have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
    split at hpairs
    all_goals
      obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
      simp only [pure, Except.pure, Except.ok.injEq] at hpairs
      subst hpairs
      exact fun x hx => Array.mem_append_left _ hx
  have hrm : r ∈ (if s.additionalPaths then exposed (Bgp.ribSettings bp) ks.bgp ks.bgpBest else ks.bgpBest).toList := by
    simp [hap, Array.mem_toList_iff, hr]
  obtain ⟨zs, hzs⟩ := collect_each hfrom hrm
  simp only [hadv, Bool.true_or, ↓reduceIte, bind, Except.bind] at hzs
  split at hzs
  · cases hzs
  · rename_i ox hox
    refine ⟨ox, hox, fun e he => ?_⟩
    subst he
    apply mem_foldl_dedupPush
    have hpr : (r, e) ∈ pairs := hsub _ (collect_mem hfrom hrm (zs := #[(r, e)])
      (by simp [hadv, hox, bind, Except.bind, pure, Except.pure]) (by simp))
    refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
    simp only [hap]
    rfl


/-! ## The oracles are sound -/

theorem lookup_map (g : String → Option Nat × Bool × Bool) : ∀ (l : List String) (re : String) v,
    (l.map fun x => (x, g x)).lookup re = some v → v = g re := by
  intro l
  induction l with
  | nil => intro re v h; simp at h
  | cons a l ih =>
    intro re v h
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i hb; simp at h; subst h; simp at hb; rw [hb]
    · exact ih re v h

theorem ROT_sound {wan : Bool} {t : Nat} {re : String} {b : Bool} (h : ROT wan t re = some b) {S : String}
    (hF : ∃ SW, PathStr AF t S SW) (hE : wan = true → ∃ SW, PathStr AE t S SW) : regexFind re S = .ok b := by
  unfold ROT at h
  cases hl : rxTable.lookup re with
  | none => rw [hl] at h; simp at h
  | some v =>
    rw [hl] at h
    have hv := lookup_map rxInfo allRegexes re v hl
    obtain ⟨cls, dot, never⟩ := v
    unfold rxInfo at hv
    cases hp : Regex.parse re with
    | error e => rw [hp] at hv; simp at hv; obtain ⟨rfl, rfl, rfl⟩ := hv; simp at h
    | ok R =>
      rw [hp] at hv
      simp only [Prod.mk.injEq] at hv
      obtain ⟨hcls, hdot, hnev⟩ := hv
      rw [regexFind_of_parse hp]
      simp only at h
      split at h
      · simp at h; subst h; rw [find_dotStar (hdot ▸ ‹dot = true›)]
      · rename_i hd
        have hd' : isDotStar R = false := by rw [← hdot]; simpa using hd
        split at h
        · rename_i hwn
          simp at h; subst h
          simp only [Bool.and_eq_true] at hwn
          obtain ⟨SW, hps⟩ := hE hwn.1
          have : RO AE t re = some false := by
            simp only [RO, hp, hd', Bool.false_eq_true, ↓reduceIte]
            rw [← hnev, hwn.2]; rfl
          have := RO_sound this hps
          rwa [regexFind_of_parse hp] at this
        · cases hcu : cls with
          | none => rw [hcu] at h; simp at h
          | some u =>
            rw [hcu] at h
            simp only at h
            split at h
            · rename_i hut
              simp at h; subst h
              obtain ⟨SW, hps⟩ := hF
              have hc := hcls.symm.trans hcu
              unfold classOf at hc
              rw [hp] at hc
              simp only [Option.map_eq_some_iff] at hc
              obtain ⟨u0, hu0, rfl⟩ := hc
              have hfind := List.find?_some hu0
              have hmem := List.mem_of_find?_eq_some hu0
              have : RO AF t re = some false := by
                simp only [RO, hp, hd', Bool.false_eq_true, ↓reduceIte]
                split
                · rfl
                · rw [if_pos]
                  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
                  exact ⟨u0, hmem, by simpa using hut, hfind⟩
              have := RO_sound this hps
              rwa [regexFind_of_parse hp] at this
            · simp at h


/-! ## Knowledge of routes is sound -/

theorem ca_fab : ∀ f ∈ caASes, f ∈ fabASes := by
  have := netSafe_true
  simp only [netSafe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem pathStr_of {t : Nat} {fs asns : List Nat} (hfs : ∀ f ∈ fs, f ∈ caASes) (hw : WOK t asns) :
    PathStr AF t (AsPath.render ((fs ++ 64500 :: asns).map AsSet.single).toArray)
      (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
  have hfab : ∀ f ∈ fs, f ∈ fabASes := fun f hf => ca_fab f (hfs f hf)
  refine ⟨fChars fs, wChars asns, render_FW fs asns, render_W asns, AF_accepts hfab, AW_accepts hw.1, ?_, hw.2⟩
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact chars_alpha_F hfab c h
  · exact chars_alpha_W c h

theorem pathStrE_of {t : Nat} {asns : List Nat} (hw : WOK t asns) :
    PathStr AE t (AsPath.render ((64500 :: asns).map AsSet.single).toArray)
      (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
  refine ⟨[], wChars asns, by rw [render_W]; rfl, render_W asns, AE_accepts, AW_accepts hw.1, ?_, hw.2⟩
  intro c hc
  exact chars_alpha_W c (by simpa using hc)

theorem goodCK_sound {p : Prefix} {t tier : Nat} {r : Route} (hg : GoodR p t tier r) :
    ∀ c b, goodCK tier c = some b → r.communities.contains c = b := by
  obtain ⟨_, _, _, he, hne, hna, hd, _⟩ := hg
  intro c b h
  simp only [goodCK] at h
  split at h
  · rename_i hc; simp at hc h; subst hc h; exact he
  · split at h
    · rename_i hc; simp at hc; subst hc
      split at h
      · rename_i ht; simp at h; subst h; exact hd (by simpa using ht)
      · simp at h
    · split at h
      · rename_i hc; simp at h; subst h
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | rfl
        · exact hne
        · exact hna
      · simp at h

theorem Kgood_sound {p : Prefix} {t tier : Nat} {r : Route} (hg : GoodR p t tier r) (c : Configuration) :
    ∀ g v w, Kof c (goodCK tier) (ROT false t) (fun _ => none) g = some v → GuardV c r g w → w = v := by
  have hck := goodCK_sound hg
  obtain ⟨_, _, _, _, _, _, _, fs, asns, hpath, _, hfs, hw⟩ := hg
  refine Kof_sound hck ?_ (by intro n b l h; simp at h)
  intro re b h
  refine ROT_sound h ⟨_, by rw [hpath]; exact pathStr_of hfs hw⟩ (by intro h; simp at h)

theorem wanCK_sound {t : Nat} {r : Route} (hio : InOrder t r) :
    ∀ c b, wanCK c = some b → r.communities.contains c = b := by
  obtain ⟨_, _, hd, hx, hne, hna⟩ := hio
  rw [communitiesOf_eq] at hd hx hne hna
  intro c b h
  simp only [wanCK, Bool.or_eq_true, beq_iff_eq] at h
  split at h
  · rename_i hc; simp at h; subst h
    rcases hc with ((rfl | rfl) | rfl) | rfl <;> assumption
  · simp at h

theorem wanOf {t : Nat} {r : Route} (hio : InOrder t r) :
    ∃ asns, r.asPath = ((64500 :: asns).map AsSet.single).toArray ∧ WOK t asns := by
  obtain ⟨hcls, ⟨asns, hap, hasns⟩, _⟩ := hio
  refine ⟨asns, hap, hasns, fun v h1 h8 => ?_⟩
  have := hcls v h1 h8
  unfold InClass at this
  rwa [hap] at this


/-! ## One update gives a route -/

def HasR (p : Prefix) (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = p

theorem containsAs_map (L : List Nat) (a : Nat) :
    Bgp.AsPath.containsAs (L.map AsSet.single).toArray a = L.contains a := by
  simp [Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single, List.any_map, Function.comp_def,
    List.contains_eq_any_beq]
  rw [Bool.eq_iff_iff]; simp [List.any_eq_true]


theorem hold_eq (i : Fin N.size) (Y : N.system.States) : N.states Y N.routers[i].index = Y i := by
  obtain ⟨hidx, _⟩ := routerSafe_parts i
  rw [hidx, states_eq Y i i.isLt]

theorem announce_nh {N' : Network} {p : Prefix} {t : Nat} {i : Fin N'.size} {x : Input}
    (hx : Announced N' p t i x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨nw, ap, cs, med, org, hae⟩ := hx.1 a ha
  rw [hae]; rfl

theorem isCore_of {i : Fin N.size} (h : tierOf i = 2) : IsCore N i := by
  have := netSafe_true
  simp only [netSafe, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  have h2 := this.1.2 i.val (by have := N_size; have := i.isLt; omega)
  unfold IsCore hostOf
  have e : N.routers[i.val]! = N.routers[i] := by simp
  rw [e] at h2
  rw [h2, h]

theorem select_has {st : RouterState} {bp : BgpProcess} {main : Rib} {old : RouterState} {cands : Array Route}
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings bp) main old.bgp cands) {y : Route}
    (hy : y ∈ cands) : ∃ b ∈ st.bgpBest, b.network = y.network := by
  have e2 : st.bgpBest = (selectBgp (Bgp.ribSettings bp) main old.bgp cands).2 := by rw [← hsel]
  rw [e2]
  exact selectBgp_nonempty hy

/-- **A core that updates with a resolved main RIB has a route for `p`.** -/
theorem live_core {p : Prefix} {t : Nat} (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin N.size)
    (hcore : tierOf i = 2) (Y : N.system.States) (x : Input) (hx : Announced N p t i x)
    (hres : Res i (Y i)) : HasR p (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N stepCheck_true i Y x (announce_nh hx)
  rw [hupd]
  obtain ⟨_, ⟨bp, hbp, _⟩, _, _, _, _, _, _, _, _, hext⟩ := routerSafe_parts i
  obtain ⟨_, _, _, _, _, _, hbg, _⟩ := step_parts hst
  rw [hold_eq] at hbg
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbg
  obtain ⟨a, ha, han, e, he, hea⟩ := hx.2.2 (isCore_of hcore)
  -- the peer the router finds for the announcement
  obtain ⟨e', he'⟩ : ∃ e', N.routers[i].externalPeers.find? (·.1 == a.1) = some e' := by
    cases hf : N.routers[i].externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      have := Array.find?_eq_none.mp hf e he
      simp [hea] at this
  have he'm : e' ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some he'
  have he'a : e'.1 = a.1 := by simpa using Array.find?_some he'
  obtain ⟨oz, hoz⟩ := cands_ext_import hc ha he'
  obtain ⟨sw, hsw, _⟩ := hext e' he'm
  -- the WAN route is in order
  have hio := hx.2.1 a ha han
  obtain ⟨asns, hap, hw⟩ := wanOf hio
  obtain ⟨nw, ap, cs, med, org, hae⟩ := hx.1 a ha
  -- what the live check says
  have hlive := netLive_of h1 h8
  simp only [netLive, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hlive
  have hcl : 8 ≤ i.val ∧ i.val < 12 := by
    unfold tierOf at hcore; split at hcore
    · omega
    · split at hcore
      · omega
      · omega
  have hwl := hlive.1 (i.val - 8) (by omega)
  rw [show 8 + (i.val - 8) = i.val by omega] at hwl
  simp only [wanLive, Bool.and_eq_true, Array.all_eq_true'] at hwl
  have e1 : N.routers[i.val]! = N.routers[i] := by simp
  rw [e1] at hwl
  have hwe := hwl.2 e' he'm
  rw [hsw] at hwe
  simp only [List.all_eq_true] at hwe
  -- the import accepts
  have hrx := routerExtra_of i
  simp only [routerExtra, Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq] at hrx
  rw [e1] at hrx
  obtain ⟨⟨⟨_, _⟩, hexs⟩, hfab⟩ := hrx
  have hK : ∀ g v w, Kof N.routers[i].config wanCK (ROT true t) fabPO g = some v →
      GuardV N.routers[i].config a.2 g w → w = v := by
    refine Kof_sound (wanCK_sound hio) ?_ ?_
    · intro re b h
      have hps : PathStr AF t a.2.asPath.render (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
        rw [hap]; simpa using pathStr_of (fs := []) (by simp) hw
      refine ROT_sound h ⟨_, hps⟩ (fun _ => ⟨_, by rw [hap]; exact pathStrE_of hw⟩)
    · intro name b l hpo hl
      simp only [fabPO] at hpo
      split at hpo
      · rename_i hn
        simp at hn hpo; subst hn hpo
        rw [hl] at hfab
        rw [han]; exact onlyFabric_sound hfab hp
      · simp at hpo
  have hloop : Bgp.AsPath.containsAs a.2.asPath e'.2.localAs = false := by
    rw [hap, containsAs_map]
    have hge := (hexs e' he'm).2
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · have := (hw.1 y hy).2; omega
  have hsome := import_accept hsw hK hwe (by rw [hae]; rfl) hloop hoz
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, _, _, _, hzn, _, _, _, hznh⟩ := import_facts hsw (K0_sound _ a.2) hoz
  have hzres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    have hnh : z.nextHop = .ip a.1 := hznh a.1 (by rw [hae]; rfl)
    simp only [resolvedIn, hnh, Bool.or_eq_true]
    right
    rw [← he'a]; exact hres.2 e' he'm
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e' he' z hoz hzres
  obtain ⟨b, hb, hbn⟩ := select_has hsel hy
  have : y.network = z.network := by simpa [sourceKey] using congrArg Prod.fst hyk
  exact ⟨b, hb, by rw [hbn, this, hzn, han]⟩


/-- A route exported down a link is good for the tier below, and its next hop is the sender. -/
theorem export_good {p : Prefix} {t i : Nat} (hi : i < 20) {l : BgpLink} (hs : linkSafe i l = true)
    (hdn : isDown l.sender i = true) {z x : Route} (hz : GoodR p t (tierOf l.sender) z)
    (hx : Bgp.exportRoute (N.routers[l.sender]!).config l.session.reverse z = .ok (some x)) :
    GoodR p t (tierOf i) x ∧ x.nextHop = .ip l.session.remoteIp ∧
    ∃ fs asns, x.asPath = ((fs ++ 64500 :: asns).map AsSet.single).toArray ∧
      (∀ f ∈ fs, f ≠ asOf i) ∧ (∀ a ∈ asns, a < 4200000000) := by
  obtain ⟨_, heb, hsc, hsx, _, _, _, hla, _, _, se, si, hse, hsi, hel, hil, _⟩ := linkSafe_parts hs
  obtain ⟨sets, hmem, hpath, hnet, hgen, hbs, hcomm, hnh⟩ := export_facts hse heb hsc hsx (K0_sound _ z) hx
  obtain ⟨hlo, hdo⟩ := hel _ hmem rfl
  simp only at hlo hdo
  have hl1 := litsOK_iff hlo
  obtain ⟨hzn, hzb, hzg, hze, hzne, hzna, hzd, fs, asns, hzp, hzl, hzf, hzw⟩ := hz
  have htier : tierOf l.sender = tierOf i + 1 := by simpa [isDown] using hdn
  have hk12 : l.sender < 12 := tier2_lt (by omega)
  have hnot : ∀ c, c ∉ z.communities.toArray → (∀ d ∈ sets.flatMap scLits, d ≠ c) → c ∉ x.communities.toArray := by
    intro c h1 h2 h3
    rcases ((hcomm c).mp h3).1 with h | ⟨_, h⟩
    · exact h1 h
    · exact h2 c h rfl
  have hyes : ∀ c, c.isStandard = true → (c ∈ z.communities.toArray ∨ c ∈ sets.flatMap scLits ∧ sets.any isSC = true) →
      c ∈ x.communities.toArray := by
    intro c hst hc
    apply (hcomm c).mpr
    refine ⟨?_, hst⟩
    rcases hc with hc | ⟨hc, hsc⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hsc, hc⟩
  have hex := extraOK_true
  simp only [extraOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at hex
  obtain ⟨⟨⟨⟨_, _⟩, hedge⟩, _⟩, hinj⟩ := hex
  refine ⟨⟨by rw [hnet, hzn], hbs, by rw [hgen, hzg], ?_, ?_, ?_, ?_, ?_⟩, by rw [hnh]; rfl, ?_⟩
  · exact contains_iff.mpr (hyes _ isStandard_ext (Or.inl (contains_iff.mp hze)))
  · exact contains_false.mpr (hnot _ (contains_false.mp hzne) (fun d hd => (hl1 d hd).1))
  · exact contains_false.mpr (hnot _ (contains_false.mp hzna) (fun d hd => (hl1 d hd).2))
  · intro _
    apply contains_iff.mpr
    apply hyes _ isStandard_down
    rcases hdo with h | h
    · exact Or.inl (contains_iff.mp (hzd h))
    · obtain ⟨h1, h2⟩ := addsC_iff h; exact Or.inr ⟨h2, h1⟩
  · refine ⟨asOf l.sender :: fs, asns, ?_, ?_, ?_, hzw⟩
    · rw [hpath, hla, hzp, path_cons]
    · simp only [List.length_cons]; omega
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact asOf_ca hk12
      · exact hzf f hf
  · refine ⟨asOf l.sender :: fs, asns, by rw [hpath, hla, hzp, path_cons], ?_, fun a ha => (hzw.1 a ha).2⟩
    have hfs_ca : ∀ f ∈ asOf l.sender :: fs, f ∈ caASes := by
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact asOf_ca hk12
      · exact hzf f hf
    intro f hf
    by_cases h12 : 12 ≤ i
    · intro hfe
      have := hedge (i - 12) (by omega)
      rw [show 12 + (i - 12) = i by omega] at this
      exact this f (hfs_ca f hf) hfe.symm
    · have h2 : tierOf i ≠ 2 := by have := tierOf_le l.sender; omega
      have hti : tierOf i = 1 := by
        unfold tierOf at h2 ⊢
        by_cases h8 : i < 8
        · simp [h8]
        · simp [h8, show i < 12 by omega] at h2
      have hfs0 : fs = [] := by
        have : fs.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst hfs0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      intro hfe
      have := hinj l.sender (by omega) i (by omega) (by simpa using hfe)
      subst this
      omega


theorem asOf_ge (i : Nat) : 4200000000 ≤ asOf i := by
  unfold asOf; split <;> (try split) <;> omega

/-- **A router that reads, on a live link, a neighbor with a route gets one.** -/
theorem live_link {p : Prefix} {t : Nat} (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p t i x) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hlive : liveLink t i l = true)
    (hdn : isDown l.sender i = true) (hres : Res i (Y i)) (k : Fin N.size) (hk : k.val = l.sender)
    (hkr : HasR p (Y k)) (hkI : Inv p t k (Y k)) : HasR p (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N stepCheck_true i Y x (announce_nh hx)
  rw [hupd]
  obtain ⟨_, ⟨bp, hbp, _⟩, _⟩ := routerSafe_parts i
  obtain ⟨_, _, _, _, _, _, hbg, _⟩ := step_parts hst
  rw [hold_eq] at hbg
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbg
  have hls := linkSafe_of hl
  obtain ⟨hlt, heb, hsc, hsx, harao, hadd, hgen, hla, hla', hud, se, si, hse, hsi, _, _, _⟩ := linkSafe_parts hls
  have hlt' : l.sender < N.size := by rw [N_size]; exact hlt
  have e1 : N.routers[l.sender]! = N.routers[k] := by
    have : N.routers[l.sender]! = N.routers[l.sender] := by simp [hlt']
    rw [this]; congr 1; exact hk.symm
  have hk' : N.routers[l.sender]? = some N.routers[l.sender]! := by simp [hlt']
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk'
  have hstk : N.states Y l.sender = Y k := by rw [states_eq Y _ hlt']; congr 1; exact Fin.ext hk.symm
  rw [hstk] at hxs
  obtain ⟨r, hr, hrn⟩ := hkr
  have hgood : GoodR p t (tierOf l.sender) r := by rw [← hk]; exact hkI r (Or.inr (Or.inr hr)) hrn
  obtain ⟨_, ⟨bpk, hbpk, _⟩, _⟩ := routerSafe_parts k
  have hrx := routerExtra_of i
  simp only [routerExtra, Bool.and_eq_true, Array.all_eq_true'] at hrx
  have e2 : N.routers[i.val]! = N.routers[i] := by simp
  rw [e2] at hrx
  have hadv := (hrx.1.1.2 l hl).1
  obtain ⟨ox, hox, hmemx⟩ := exports_has hxs (by rw [e1]; exact hbpk) hadd hadv hr
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hgood.2.1
  obtain ⟨pre, hpre⟩ := preExport_some hattrs heb harao
    (by have := hgood.2.2.2.2.2.1; simpa [Route.communities, hattrs] using this)
    (by have := hgood.2.2.2.2.1; simpa [Route.communities, hattrs] using this)
  -- the live check
  unfold liveLink at hlive
  rw [e2] at hlive hsi
  simp only [hse, hsi, Bool.and_eq_true, List.all_eq_true] at hlive
  have hsome := export_accept hse (Kgood_sound hgood _) hlive.1 hpre hox
  obtain ⟨e, rfl⟩ := Option.isSome_iff_exists.mp hsome
  have hi20 : i.val < 20 := by have := N_size; have := i.isLt; omega
  obtain ⟨hge, hnh, fs, asns, hepath, hfs, hasns⟩ := export_good hi20 hls hdn hgood hox
  have he : e ∈ xs := hmemx e rfl
  obtain ⟨oz, hoz⟩ := cands_recv_import hc hl hk' (by rw [hstk]; exact hxs) he
  have hne : ∀ y ∈ fs ++ 64500 :: asns, y ≠ asOf i.val := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hfs y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : (64500:Nat) < 4200000000) (asOf_ge _))
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hasns y hy) (asOf_ge _))
  have hloop : Bgp.AsPath.containsAs e.asPath l.session.localAs = false := by
    rw [hepath, containsAs_map, hla']
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro y hy h
    exact hne y hy (by first | exact h | exact h.symm)
  have hsome' := import_accept hsi (Kgood_sound hge _) hlive.2 hge.2.1 hloop hoz
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp hsome'
  obtain ⟨_, _, _, _, hzn, _, _, _, hznh⟩ := import_facts hsi (K0_sound _ e) hoz
  have hzres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    have hnh' : z.nextHop = .ip l.session.remoteIp := hznh _ hnh
    simp only [resolvedIn, hnh', Bool.or_eq_true]
    right; exact hres.1 l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk' xs (by rw [hstk]; exact hxs) e he z
    hoz hzres
  obtain ⟨b, hb, hbn⟩ := select_has hsel hy
  have : y.network = z.network := by simpa [sourceKey] using congrArg Prod.fst hyk
  exact ⟨b, hb, by rw [hbn, this, hzn, hge.1]⟩

end FT
