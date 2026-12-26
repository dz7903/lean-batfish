import experiments.fattree.runs.trial.Inv

/-!
# Updates keep the invariant
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

/-! ## AS paths -/

theorem containsAs_cons (a b : Nat) (path : AsPath) :
    Bgp.AsPath.containsAs (#[AsSet.single a] ++ path) b = (a == b || Bgp.AsPath.containsAs path b) := by
  simp only [Bgp.AsPath.containsAs, Array.any_append]
  congr 1
  by_cases h : a = b
  · subst h; simp [AsSet.single, Bgp.AsSet.contains]
  · have : (b == a) = false := by simpa using Ne.symm h
    simp [AsSet.single, Bgp.AsSet.contains, h, this, Ne.symm h]

theorem containsAs_small {path : AsPath} {b : Nat} (h : ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000)
    (hb : 4200000000 ≤ b) : Bgp.AsPath.containsAs path b = false := by
  apply Bool.eq_false_iff.mpr
  intro h'
  simp only [Bgp.AsPath.containsAs, Array.any_eq_true, Bgp.AsSet.contains,
    Array.contains_iff_mem] at h'
  obtain ⟨i, hi, hc⟩ := h'
  have hlt := h path[i] (Array.getElem_mem hi) b hc
  exact absurd hlt (Nat.not_lt.mpr hb)

theorem forb_big : ∀ c : Fin N.size, tierOf c = 2 → ∀ a ∈ forb c, 4200000000 ≤ a := by
  have : (allFin.all fun c => tierOf c != 2 || (forb c).all (4200000000 ≤ ·)) = true := by
    native_decide
  intro c hc a ha
  have := List.all_eq_true.mp this c (List.mem_finRange c)
  simp only [hc, bne_self_eq_false, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at this
  exact this a ha

/-! ## Links -/

theorem linkPass_eq (S : List Nat) (v : Fin N.size) (l : BgpLink) (hs : l.sender < N.size) :
    linkPass S v l = match expRes N.routers[l.sender].config l.session.reverse (prof S l.sender) with
      | some (true, P1) => impRes N.routers[v].config l.session P1
      | some (false, _) => some (false, [])
      | none => none := by
  unfold linkPass expRes impRes
  simp only [Array.getElem?_eq_getElem hs, Array.getElem?_eq_getElem v.isLt]
  split <;> (rename_i h; simp only [h]) <;> rfl

theorem good_bgp {p : Prefix} {S : List Nat} {i : Nat} {w : Route} (hw : Good p S i w)
    (hn : w.network = p) : w.isBgpRoute = true := by
  obtain ⟨hb, -, -, -, -, hg⟩ := hw hn
  simp [Route.isBgpRoute, hb, hg]

theorem importRoute_loop {c : Configuration} {s : Bgp.Session} {y : Route} {attrs : BgpAttrs}
    (hb : y.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = true) :
    Bgp.importRoute c s y = .ok none := by
  unfold Bgp.importRoute
  simp [hb, hloop, pure, Except.pure]

theorem hasProf_same {P Q : List Community} {x : Route} (h : HasProf P x) (hs : sameOnT P Q = true) :
    HasProf Q x := by
  intro c hc
  rw [h c hc]
  simp only [sameOnT, List.all_eq_true, beq_iff_eq] at hs
  exact hs c hc

/-- A route imported over a link of the fabric keeps the invariant. -/
theorem good_link {p : Prefix} (hp : External p) {S : List Nat} (hck : Cks S) (v : Fin N.size)
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) {ks : RouterState} (hks : Inv p S l.sender ks)
    {xs : Array Route} (hxs : k.exports ks l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    {y : Route} (hy : Bgp.importRoute N.routers[v].config l.session x = .ok (some y)) :
    Good p S v y := by
  intro hyp
  obtain ⟨hs, hss, hsr, hadd, hgen, k', hk', _, hkfmt, hkrfl⟩ := (rf v).links l hl
  have hkk' : k' = N.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hs] at hk'; exact (Option.some.inj hk').symm
  subst hkk'
  have hkk : k = N.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hs] at hk; exact (Option.some.inj hk).symm
  subst hkk
  have hxp : x.network = p := (importRoute_network hy).1.symm.trans hyp
  obtain ⟨w, hwU, hwin, hw⟩ := exports_inBlock (block := fun q => q == p)
    (U := ks.bgpBest ++ ks.main) hxs
    (fun r hr _ => Array.mem_append_left _ hr) (fun r hr _ => Array.mem_append_right _ hr) hadd
    (by simp [hgen]) hx (by simp [InBlock, hxp])
  have hwn : w.network = p := by simpa [InBlock] using hwin
  have hwg : Good p S l.sender w := by
    rcases Array.mem_append.mp hwU with h | h
    · exact hks.2.2 w h
    · exact hks.1 w h
  have hw : Bgp.exportRoute N.routers[l.sender].config l.session.reverse w = .ok (some x) := by
    rcases hw with hw | ⟨hnb, _⟩
    · exact hw
    · rw [good_bgp hwg hwn] at hnb; cases hnb
  obtain ⟨hwb, hwprof, hwav, hwproto, hwnr, hwgen⟩ := hwg hwn
  obtain ⟨wattrs, hwattrs⟩ := Option.isSome_iff_exists.mp hwb
  have hinv := hck.link v l hl
  unfold linkInvB at hinv
  rw [linkPass_eq S v l hs] at hinv
  have hpfx_k : NoPfx N.routers[l.sender].config w.network := noPfx_of hkrfl (hwn ▸ hp)
  cases he : expRes N.routers[l.sender].config l.session.reverse (prof S l.sender) with
  | none => rw [he] at hinv; cases hinv
  | some res =>
    obtain ⟨acc1, Q1⟩ := res
    have hcomm : ∀ c, w.communities.contains c = wattrs.communities.contains c := by
      intro c; simp [Route.communities, hwattrs]
    obtain ⟨y1, hy1, hy1n, hy1nh, hy1p, hy1nr, hy1g, hy1b, hy1a, hy1prof⟩ :=
      exportRoute_eq hsr hwattrs
        (by rw [← hcomm, hwprof _ (by simp [T]), hck.noAdv ⟨l.sender, hs⟩])
        (by rw [← hcomm, hwprof _ (by simp [T]), hck.noExp ⟨l.sender, hs⟩])
        hwproto hkfmt hpfx_k hwprof he
    rw [hw] at hy1
    cases acc1 with
    | false => simp at hy1
    | true =>
      simp only [if_true, Except.ok.injEq, Option.some.injEq] at hy1
      subst hy1
      rw [he] at hinv
      simp only [] at hinv
      cases hi : impRes N.routers[v].config l.session Q1 with
      | none => rw [hi] at hinv; cases hinv
      | some res2 =>
        obtain ⟨acc2, Q2⟩ := res2
        rw [hi] at hinv
        obtain ⟨xattrs, hxattrs⟩ := Option.isSome_iff_exists.mp hy1b
        cases hloop : Bgp.AsPath.containsAs xattrs.asPath l.session.localAs with
        | true => rw [importRoute_loop hxattrs hloop] at hy; cases hy
        | false =>
          have hnh : x.nextHopIp? = some l.session.reverse.localIp := by
            simp [Route.nextHopIp?, hy1nh]
          obtain ⟨z, hz, hzn, hznh, hzp, hznr, hzg, hzb, hza, hzprof⟩ :=
            importRoute_eq hxattrs hloop hnh hss.ebgp (rf v).fmt
              (noPfx_of (rf v).rfl (hxp ▸ hp)) hy1prof hi
          rw [hy] at hz
          cases acc2 with
          | false => simp at hz
          | true =>
            simp only [if_true, Except.ok.injEq, Option.some.injEq] at hz
            subst hz
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hinv
            obtain ⟨⟨hsame, hnotin⟩, hsub⟩ := hinv
            refine ⟨hzb, hasProf_same hzprof hsame, ?_, hzp, hznr.trans hy1nr, hzg.trans (hy1g.trans hwgen)⟩
            intro a ha
            rw [hza, hy1a, containsAs_cons]
            have h1 : (l.session.reverse.localAs == a) = false := by
              apply beq_false_of_ne
              rintro rfl
              rw [List.contains_iff_mem.mpr ha] at hnotin
              cases hnotin
            rw [h1, Bool.false_or]
            exact hwav a (List.contains_iff_mem.mp (hsub a ha))

theorem hasProf_wan {S : List Nat} (hck : Cks S) {r : Route} (h : InOrder S r) :
    HasProf (wanProf S) r := by
  obtain ⟨hten, hdown, hext, hnoe, hnoa, _⟩ := h
  have hc : communitiesOf r = r.communities := rfl
  intro c hcT
  simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hcT
  have ht : ∀ t, 1 ≤ t → t ≤ 8 → r.communities.contains (tenantTag t) = (wanProf S).contains (tenantTag t) := by
    intro t h1 h8
    rw [hck.wten t h1 h8]
    have := hten t h1 h8
    rw [hc] at this
    cases hm : r.communities.contains (tenantTag t) <;> simp_all
  rcases hcT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht 1 (by omega) (by omega)
  · exact ht 2 (by omega) (by omega)
  · exact ht 3 (by omega) (by omega)
  · exact ht 4 (by omega) (by omega)
  · exact ht 5 (by omega) (by omega)
  · exact ht 6 (by omega) (by omega)
  · exact ht 7 (by omega) (by omega)
  · exact ht 8 (by omega) (by omega)
  · rw [hck.wother _ (by simp)]; exact hdown
  · rw [hck.wother _ (by simp)]; exact hext
  · rw [hck.wother _ (by simp)]; exact hnoe
  · rw [hck.wother _ (by simp)]; exact hnoa

theorem impRes_eq {c : Configuration} {s : Bgp.Session} {ip : RoutingPolicy}
    (h : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some ip) (P : List Community) :
    impRes c s P = polRes c P ip := by
  unfold impRes; rw [h]

/-- A route imported from the WAN keeps the invariant. -/
theorem good_wan {p : Prefix} (hp : External p) {S : List Nat} (hck : Cks S)
    {W : List (Fin N.size)} (v : Fin N.size) {x : Input} (hadm : Announced N p S W v x)
    {a : Ip × Route} (ha : a ∈ x) {e : Ip × Bgp.Session}
    (he : N.routers[v].externalPeers.find? (·.1 == a.1) = some e) {y : Route}
    (hy : Bgp.importRoute N.routers[v].config e.2 a.2 = .ok (some y)) : Good p S v y := by
  intro hyp
  have hap : a.2.network = p := (importRoute_network hy).1.symm.trans hyp
  have hord := hadm.2.1 a ha hap
  obtain ⟨n, path, comms, med, origin, ha2⟩ := hadm.1 a ha
  have hem := Array.mem_of_find?_eq_some he
  obtain ⟨htier, hebgp, hlas⟩ := ext_facts v e hem
  have hw := hck.wan v htier
  unfold wanB at hw
  rw [Array.getElem?_eq_getElem v.isLt] at hw
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hw
  have hwe := (hw e hem).2
  have hsmall : ∀ s ∈ a.2.asPath, ∀ b ∈ s.asns, b < 4200000000 := hord.2.2.2.2.2
  obtain ⟨attrs, hb⟩ : ∃ attrs, a.2.bgp = some attrs := ⟨_, by rw [ha2]; rfl⟩
  have hpa : attrs.asPath = path := by
    rw [ha2] at hb; simp only [announcement, Option.some.injEq] at hb; rw [← hb]
  have hpath : a.2.asPath = path := by rw [ha2]; rfl
  have hnh : a.2.nextHopIp? = some a.1 := by rw [ha2]; rfl
  have hloop := containsAs_small (hpa ▸ hpath ▸ hsmall) hlas
  split at hwe
  · rename_i ip hip
    split at hwe
    · rename_i Q hQ
      obtain ⟨z, hz, hzn, hznh, hzp, hznr, hzg, hzb, hza, hzprof⟩ :=
        importRoute_eq (c := N.routers[v].config) (s := e.2) hb hloop hnh hebgp (rf v).fmt
          (noPfx_of (rf v).rfl (hap ▸ hp)) (hasProf_wan hck hord) ((impRes_eq hip _).trans hQ)
      rw [hy] at hz
      simp only [if_true, Except.ok.injEq, Option.some.injEq] at hz
      subst hz
      refine ⟨hzb, hasProf_same hzprof hwe, ?_, hzp, ?_, ?_⟩
      · intro b hbf
        rw [hza, hpath]
        exact containsAs_small (hpath ▸ hsmall) (forb_big v htier b hbf)
      · rw [hznr, ha2]; rfl
      · rw [hzg, ha2]; rfl
    · rename_i Q hQ
      obtain ⟨z, hz, -⟩ :=
        importRoute_eq (c := N.routers[v].config) (s := e.2) hb hloop hnh hebgp (rf v).fmt
          (noPfx_of (rf v).rfl (hap ▸ hp)) (hasProf_wan hck hord) ((impRes_eq hip _).trans hQ)
      rw [hy] at hz; simp at hz
    · cases hwe
  · cases hwe

theorem states_eq (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states]

theorem cands_good {p : Prefix} (hp : External p) {S : List Nat} (hck : Cks S)
    {W : List (Fin N.size)} (v : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ w : Fin N.size, Inv p S w (Y w)) {x : Input} (hadm : Announced N p S W v x) {bp : BgpProcess}
    (hbp : N.routers[v].bgp = some bp) {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers bp (N.states Y) (N.states Y N.routers[v].index)
      oldMain x = .ok cands) : ∀ y ∈ cands, Good p S v y := by
  intro y hy
  have hold : N.states Y N.routers[v].index = Y v := by rw [index_eq]; exact states_eq Y v
  rw [hold] at hc
  obtain ⟨_, _, hagg, _⟩ := (rf v).bp
  rcases bgpCandidates_from hc hy with ⟨pol, mech, w, hw, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x', hx', himp⟩ | ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hyy⟩
  · intro hyp
    have hwn : w.network = p := (redistribute_network hred).symm.trans hyp
    rw [redistribute_bgpRoute (good_bgp ((hY v).1 w hw) hwn)] at hred
    cases hred
  · rw [(rf v).ann] at ha; simp at ha
  · have hs := ((rf v).links l hl).1
    have hks : Inv p S l.sender (N.states Y l.sender) := by
      rw [states_eq Y ⟨l.sender, hs⟩]; exact hY ⟨l.sender, hs⟩
    exact good_link hp hck v hl hk hks hxs hx' himp
  · exact good_wan hp hck v hadm ha he himp
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
    obtain ⟨bp', hbp', hagg', _⟩ := (rf v).bp
    rw [hbp] at hbp'; cases hbp'
    rw [hagg'] at ha; simp at ha

theorem inv_update {p : Prefix} (hp : External p) {S : List Nat} (hck : Cks S)
    {W : List (Fin N.size)} (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hadm : Announced N p S W v x) (hY : ∀ w : Fin N.size, Inv p S w (Y w)) :
    Inv p S v (N.system.update v Y x) := by
  show Inv p S v (N.routers[v].update N.routers (N.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
      step_parts hst
    obtain ⟨bp, hbp, hagg, hmp⟩ := (rf v).bp
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
    have hcg := cands_good hp hck v Y hY hadm hbp hc
    have hB : ∀ y ∈ st.bgp, Good p S v y := fun y hy =>
      hcg y (mem_selectBgp (Or.inl (by rw [← (Prod.ext_iff.mp hsel).1]; exact hy)))
    have hBB : ∀ y ∈ st.bgpBest, Good p S v y := fun y hy =>
      hcg y (mem_selectBgp (Or.inr (by rw [← (Prod.ext_iff.mp hsel).2]; exact hy)))
    refine ⟨?_, hB, hBB⟩
    intro y hy hyp
    rw [hmain] at hy
    have hy := mem_mainRib hy
    have hcst := (rf v).cst
    have hgen := (rf v).gen
    have hosp := (rf v).ospf
    have hisp := (rf v).isis
    have hcst' := hcst; have hgen' := hgen; have hosp' := hosp; have hisp' := hisp
    simp only [Fin.getElem_fin] at hcst' hgen' hosp' hisp'
    have hstat0 : stat = #[] := by
      unfold Router.activeStatics at hstat
      first | rw [hcst] at hstat | rw [hcst'] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      first | exact hstat | exact hstat.symm
    have hgens0 : gens = #[] := by
      unfold Router.generated at hgens
      simp [hgen, hgen', pure, Except.pure] at hgens
      first | exact hgens | exact hgens.symm
    have hospf0 : ospfRes.2.2.2.2 = #[] := by
      unfold Router.ospfStep at hospf
      simp [hosp, hosp', pure, Except.pure] at hospf
      subst hospf; rfl
    have hisis0 : isisRes.2.2 = #[] := by
      unfold Router.isisStep at hisis
      simp [hisp, hisp', pure, Except.pure] at hisis
      subst hisis; rfl
    rw [hstat0, hgens0, hospf0, hisis0, hbp] at hy
    simp only [Array.append_empty, Array.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨q, hq, hqc⟩ := (rf v).base y hy
      have := hp q hq
      rw [← hyp, hqc] at this
      cases this
    · obtain ⟨hy, _⟩ := Array.mem_filter.mp hy
      rcases mem_exposed hy with hy | hy
      · exact hB y hy hyp
      · exact hBB y hy hyp
  · have : N.states Y N.routers[v].index = Y v := by rw [index_eq]; exact states_eq Y v
    rw [this]
    exact hY v

end FatTree.Sol
