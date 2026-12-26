import experiments.fattree.runs.trial.StepOk

/-!
# Liveness: the CB-roots and CB-edges

`ResOk`: the main RIB resolves the addresses of the router's neighbors; every update gives it
(`res_update`). `HasP`: the router selects a route for the prefix. A core outside `W` gets one
from its WAN neighbor (`has_root`), and a router gets one over a link that is open to the tenants
from a neighbor that has one (`has_edge`).
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

def ResOk (i : Fin N.size) (X : RouterState) : Prop :=
  (∀ l ∈ N.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (∀ e ∈ N.routers[i].externalPeers, Bgp.resolvable (Rib.ofRoutes X.main) e.1 = true)

def HasP (p : Prefix) (X : RouterState) : Prop := ∃ r ∈ X.bgpBest, r.network = p

/-- A connected route of the router covers the address. -/
def coversB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
    b.network == Prefix.make ip b.network.len

def liveB (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.bgpLinks.all (fun l => coversB r l.session.remoteIp && l.sender != i.val &&
    l.session.reverse.advertiseInactive) &&
  r.externalPeers.all (fun e => coversB r e.1)

theorem liveB_all : ∀ i : Fin N.size, liveB i = true := by
  have : allFin.all liveB = true := by native_decide
  intro i
  exact List.all_eq_true.mp this i (List.mem_finRange i)

theorem mem_mainRib_min {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem resolvable_of_covers {r : Router} {ip : Ip} (h : coversB r ip = true) {rest : Array Route} :
    Bgp.resolvable (Rib.ofRoutes (mainRib (r.base ++ rest))) ip = true := by
  simp only [coversB, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨i, hi, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := h
  have hmem := mem_mainRib_min (Array.mem_append_left rest (Array.getElem_mem hi)) hnr ha hm
  exact resolvable_mainRib hmem hnf r.base[i].network.len.isLt hnet

theorem res_after (v : Fin N.size) (X : Nat → RouterState) {x : Input} {st : RouterState}
    (hst : N.routers[v].step N.routers X x = .ok st) : ResOk v st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hl := liveB_all v
  simp only [liveB, Bool.and_eq_true, Array.all_eq_true'] at hl
  refine ⟨fun l hlm => ?_, fun e he => ?_⟩
  · rw [hmain]
    simp only [Array.append_assoc]
    exact resolvable_of_covers (hl.1 l hlm).1.1
  · rw [hmain]
    simp only [Array.append_assoc]
    exact resolvable_of_covers (hl.2 e he)

theorem announced_nh {p : Prefix} {S : List Nat} {W : List (Fin N.size)} {v : Fin N.size}
    {x : Input} (hadm : Announced N p S W v x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, path, comms, med, origin, h⟩ := hadm.1 a ha
  rw [h]; rfl

/-- A router sends the export of each of its best paths, over a session that advertises
inactive routes and has no add-path. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) :
    e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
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
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem selects_of_cand (v : Fin N.size) (Y : Fin N.size → RouterState) {x : Input}
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) {p : Prefix}
    (h : ∀ bp, N.routers[v].bgp = some bp → ∀ cands,
      N.routers[v].bgpCandidates N.routers bp (N.states Y) (N.states Y N.routers[v].index)
        (Rib.ofRoutes (N.states Y N.routers[v].index).main) x = .ok cands →
      ∃ y ∈ cands, y.network = p) : HasP p st := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨bp, hbp, _, _⟩ := (rf v).bp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyp⟩ := h bp hbp cands hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  refine ⟨b, ?_, hbn.trans hyp⟩
  have h2 := (Prod.ext_iff.mp hsel).2; simp only [] at h2; rw [h2]
  exact hb

/-- A core outside `W` selects a route for the prefix after every update, when its main RIB
resolves its WAN neighbor. -/
theorem has_root {p : Prefix} (hp : External p) {S : List Nat} (hck : Cks S)
    {W : List (Fin N.size)} (c : Fin N.size) (hcore : tierOf c = 2) (hW : c ∉ W)
    (Y : Fin N.size → RouterState) (x : Input) (hadm : Announced N p S W c x)
    (hres : ResOk c (Y c)) : HasP p (N.system.update c Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq c Y (announced_nh hadm)
  rw [hupd]
  have hIsCore : IsCore N c := by
    simp only [IsCore, hostOf]
    simp only [tierOf, Array.getElem?_eq_getElem c.isLt] at hcore
    revert hcore
    cases tier N.routers[c].config.hostname <;> simp_all
  obtain ⟨a, ha, hap, e, he, hea⟩ := hadm.2.2 hIsCore hW
  refine selects_of_cand c Y hst fun bp hbp cands hc => ?_
  have hfind : ∃ e', N.routers[c].externalPeers.find? (·.1 == a.1) = some e' := by
    apply Option.isSome_iff_exists.mp
    rw [Array.find?_isSome]
    exact ⟨e, he, by simp [hea]⟩
  obtain ⟨e', he'⟩ := hfind
  have he'1 : e'.1 = a.1 := by simpa using Array.find?_some he'
  have hem := Array.mem_of_find?_eq_some he'
  obtain ⟨_, hebgp, hlas⟩ := ext_facts c e' hem
  have hacc := hck.wanAcc c hcore
  unfold wanAccB at hacc
  rw [Array.getElem?_eq_getElem c.isLt] at hacc
  simp only [Array.all_eq_true'] at hacc
  have hae := hacc e' hem
  split at hae
  · rename_i ip hip
    split at hae
    · rename_i Q hQ
      have hord := hadm.2.1 a ha hap
      obtain ⟨n, path, comms, med, origin, ha2⟩ := hadm.1 a ha
      obtain ⟨attrs, hb⟩ : ∃ attrs, a.2.bgp = some attrs := ⟨_, by rw [ha2]; rfl⟩
      have hpath : a.2.asPath = path := by rw [ha2]; rfl
      have hpa : attrs.asPath = path := by
        rw [ha2] at hb; simp only [announcement, Option.some.injEq] at hb; rw [← hb]
      have hsmall : ∀ s ∈ a.2.asPath, ∀ b ∈ s.asns, b < 4200000000 := hord.2.2.2.2.2
      have hloop := containsAs_small (hpa ▸ hpath ▸ hsmall) hlas
      have hnh : a.2.nextHopIp? = some a.1 := by rw [ha2]; rfl
      obtain ⟨z, hz, hzn, hznh, hzp, -⟩ :=
        importRoute_eq (c := N.routers[c].config) (s := e'.2) hb hloop hnh hebgp (rf c).fmt
          (noPfx_of (rf c).rfl (hap ▸ hp)) (hasProf_wan hck hord) ((impRes_eq hip _).trans hQ)
      simp only [if_true] at hz
      have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[c].index).main) z = true := by
        have hold : N.states Y N.routers[c].index = Y c := by rw [index_eq]; exact states_eq Y c
        rw [hold]
        simp only [resolvedIn, hznh]
        have := hres.2 e' hem
        rw [he'1] at this
        simp [this]
      obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).1 a ha e' he' z hz hres'
      refine ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hys
      simp only [sourceKey] at this
      rw [this, hzn, hap]
    · cases hae
  · cases hae

/-- A router selects a route for the prefix after every update, when its main RIB resolves its
neighbors and a neighbor over a link open to the tenants selects one. -/
theorem has_edge {p : Prefix} (hp : External p) {S : List Nat} (hck : Cks S)
    {W : List (Fin N.size)} (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hs : l.sender < N.size) (hlive : linkLiveB S v l = true)
    (Y : Fin N.size → RouterState) (x : Input) (hadm : Announced N p S W v x)
    (hY : ∀ w : Fin N.size, Inv p S w (Y w)) (hu : HasP p (Y ⟨l.sender, hs⟩))
    (hres : ResOk v (Y v)) : HasP p (N.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq v Y (announced_nh hadm)
  rw [hupd]
  refine selects_of_cand v Y hst fun bp hbp cands hc => ?_
  obtain ⟨_, hss, hsr, hadd, hgen, k, hk, hkb, hkfmt, hkrfl⟩ := (rf v).links l hl
  have hkk : k = N.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hs] at hk; exact (Option.some.inj hk).symm
  subst hkk
  obtain ⟨k', hk', hdef⟩ := expDef v l hl
  rw [hk] at hk'; cases hk'
  have hkc : POk N.routers[l.sender].config := pok' l.sender hs
  have hkebr := (rf ⟨l.sender, hs⟩).ebr
  obtain ⟨xs, hxs⟩ := exports_ok' hkc hkfmt hkebr hdef hadd hgen (N.states Y l.sender)
  have hks : N.states Y l.sender = Y ⟨l.sender, hs⟩ := states_eq Y ⟨l.sender, hs⟩
  obtain ⟨w, hw, hwn⟩ := hu
  obtain ⟨hwb, hwprof, hwav, hwproto, hwnr, hwgen⟩ := (hY ⟨l.sender, hs⟩).2.2 w hw hwn
  obtain ⟨wattrs, hwattrs⟩ := Option.isSome_iff_exists.mp hwb
  have hl2 := liveB_all v
  simp only [liveB, Bool.and_eq_true, Array.all_eq_true'] at hl2
  have hadv := (hl2.1 l hl).2
  unfold linkLiveB at hlive
  rw [linkPass_eq S v l hs] at hlive
  cases he : expRes N.routers[l.sender].config l.session.reverse (prof S l.sender) with
  | none => rw [he] at hlive; cases hlive
  | some res =>
    obtain ⟨acc1, Q1⟩ := res
    rw [he] at hlive
    cases acc1 with
    | false => cases hlive
    | true =>
      simp only [] at hlive
      cases hi : impRes N.routers[v].config l.session Q1 with
      | none => rw [hi] at hlive; cases hlive
      | some res2 =>
        obtain ⟨acc2, Q2⟩ := res2
        rw [hi] at hlive
        cases acc2 with
        | false => cases hlive
        | true =>
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hlive
          obtain ⟨hin, hne⟩ := hlive
          have hcomm : ∀ c, w.communities.contains c = wattrs.communities.contains c := by
            intro c; simp [Route.communities, hwattrs]
          have hpfx_k : NoPfx N.routers[l.sender].config w.network := noPfx_of hkrfl (hwn ▸ hp)
          obtain ⟨y1, hy1, hy1n, hy1nh, hy1p, hy1nr, hy1g, hy1b, hy1a, hy1prof⟩ :=
            exportRoute_eq hsr hwattrs
              (by rw [← hcomm, hwprof _ (by simp [T]), hck.noAdv ⟨l.sender, hs⟩])
              (by rw [← hcomm, hwprof _ (by simp [T]), hck.noExp ⟨l.sender, hs⟩])
              hwproto hkfmt hpfx_k hwprof he
          simp only [if_true] at hy1
          obtain ⟨bpk, hbpk⟩ := Option.isSome_iff_exists.mp hkb
          have hmem : y1 ∈ xs := by
            rw [hks] at hxs

            exact exports_mem' hxs hbpk hadd hadv hw hy1
          obtain ⟨yattrs, hyattrs⟩ := Option.isSome_iff_exists.mp hy1b
          have hya : Route.asPath y1 = yattrs.asPath := by simp [Route.asPath, hyattrs]
          have hloop : Bgp.AsPath.containsAs yattrs.asPath l.session.localAs = false := by
            rw [← hya, hy1a, containsAs_cons]
            have h1 : (l.session.reverse.localAs == l.session.localAs) = false := by
              apply beq_false_of_ne; exact fun h => hne h.symm
            rw [h1, Bool.false_or]
            exact hwav _ (List.contains_iff_mem.mp hin)
          have hnh : y1.nextHopIp? = some l.session.reverse.localIp := by
            simp [Route.nextHopIp?, hy1nh]
          have hy1net : y1.network = p := hy1n.trans hwn
          obtain ⟨z, hz, hzn, hznh, hzp, -⟩ :=
            importRoute_eq hyattrs hloop hnh hss.ebgp (rf v).fmt
              (noPfx_of (rf v).rfl (hy1net ▸ hp)) hy1prof hi
          simp only [if_true] at hz
          have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
            have hold : N.states Y N.routers[v].index = Y v := by rw [index_eq]; exact states_eq Y v
            rw [hold]
            simp only [resolvedIn, hznh]
            have := hres.1 l hl
            simp [this, Bgp.Session.reverse]
          obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs y1 hmem z hz hres'
          refine ⟨y, hy, ?_⟩
          have := congrArg Prod.fst hys
          simp only [sourceKey] at this
          rw [this, hzn, hy1net]

end FatTree.Sol
