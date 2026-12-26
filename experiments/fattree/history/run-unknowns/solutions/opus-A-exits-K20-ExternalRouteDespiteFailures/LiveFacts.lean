import experiments.fattree.runs.trial.RouterFacts
import experiments.fattree.runs.trial.Cert

/-!
# Routes for `p` spread

`Warm`: a router resolves its neighbors' addresses; every update gives it (`warm_step`).
`Ready`: a router selects a route for `p` that is active in its main RIB, so that it sends it.
A fed core outside `W` is ready after an update (`core_step`); a router reading a ready
neighbor over an open link is ready after an update (`relay_step`).
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

def Warm (N : Network) (v : Fin N.size) (x : RouterState) : Prop :=
  ∀ ip ∈ needIps N.routers[v], Bgp.resolvable (Rib.ofRoutes x.main) ip = true

def Ready (N : Network) (p : Prefix) (v : Fin N.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = p ∧ (Rib.ofRoutes x.main).isActive r = true

theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x1 x2 : Route}
    (h1 : x1 ∈ (selectBgp st main old cands).2) (h2 : x2 ∈ (selectBgp st main old cands).2)
    (hn : x1.network = x2.network) : x1 = x2 := by
  obtain ⟨q1, _, hq1⟩ := (selectBgp_best st main old cands).2 x1 h1
  obtain ⟨q2, _, hq2⟩ := (selectBgp_best st main old cands).2 x2 h2
  have e1 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq1))).2
  have e2 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq2))).2
  have : q1 = q2 := by rw [← e1, ← e2, hn]
  subst this
  rw [hq1] at hq2
  exact Option.some.inj hq2

theorem mem_mainRib_of_zero {rs : Array Route} {b : Route} (hb : b ∈ rs)
    (hnr : b.nonRouting = false) (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem announced_nextHop {N : Network} {p : Prefix} {S : List Nat} {W : List (Fin N.size)}
    {v : Fin N.size} {x : Input} (hx : Announced N p S W v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem live_of {N : Network} (h : liveB N = true) (v : Fin N.size) :
    (∀ ip ∈ needIps N.routers[v], connB N.routers[v] ip = true) ∧
    ∀ e ∈ N.routers[v].externalPeers, 4200000000 ≤ e.2.localAs ∧ e.2.isEbgp = true := by
  simp only [liveB, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Array.all_eq_true', decide_eq_true_eq] at h
  exact ⟨(h v).1, fun e he => (h v).2 e he⟩

/-- An update that succeeds gives a state whose main RIB resolves the neighbors' addresses. -/
theorem warm_of_step {N : Network} (hlive : liveB N = true) {v : Fin N.size}
    {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X x = .ok st) : Warm N v st := by
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  intro ip hip
  have hc := (live_of hlive v).1 ip hip
  simp only [connB, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨b, hb, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := hc
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_of_zero ?_ hnr ha hm) hnf b.network.len.isLt hnet
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

theorem warm_step {N : Network} (hlive : liveB N = true)
    (hok : Policy.NF2.Network.stepCheck2 N = true) {p : Prefix} {S : List Nat}
    {W : List (Fin N.size)} (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S W v x) : Warm N v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := Policy.NF2.update_ok N hok v Y x (announced_nextHop hx)
  rw [heq]
  exact warm_of_step hlive hst

/-- A successful update that has a candidate for `p` is ready. -/
theorem ready_of_cand {N : Network} (hsafe : safeB N = true) {S : List Nat}
    (hS : S ∈ tenantSets) {p : Prefix} (hp : External p) {v : Fin N.size}
    {Y : Fin N.size → RouterState} {x : Input} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) (hinv : Inv N p S v st)
    (hcand : ∀ bp cands, N.routers[v].bgp = some bp →
      N.routers[v].bgpCandidates N.routers bp (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
        .ok cands → ∃ y ∈ cands, y.network = p) : Ready N p v st := by
  obtain ⟨hshv, _, _⟩ := shape_of_safe hsafe hS v
  have hsh := shape_of hshv
  obtain ⟨bp, hbp, hmulti, _⟩ := hsh.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hos, his, hb, hstat, hgens, _, _, hmain⟩ := step_parts hst
  rw [states_self hsh] at hos his hb hstat hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hb
  obtain ⟨y, hy, hyn⟩ := hcand bp cands hbp hc
  obtain ⟨b, hbest, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hsel2 : st.bgpBest = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hsel]
  rw [← hsel2] at hbest
  refine ⟨b, hbest, hbn.trans hyn, ?_⟩
  have hbok := hinv b (Or.inr (Or.inl hbest)) (hbn.trans hyn)
  rw [hmain, activeStatics_nil hsh.statics hstat, generated_nil hsh.generated hgens,
    ospfStep_nil hsh.ospf hos, isisStep_nil hsh.isis his, hbp]
  have hexp : exposed (Bgp.ribSettings bp) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmulti]
  simp only [hexp]
  apply isActive_mainRib
  apply mem_mainRib_of_only
  · simp only [Array.append_empty, Array.mem_append, Array.mem_filter]
    exact Or.inr ⟨hbest, by simp [hbok.2.1]⟩
  · exact hbok.2.1
  · intro z hz hzn _
    simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hz
    rcases hz with hz | ⟨hz, _⟩
    · exact absurd (hzn.trans (hbn.trans hyn)) (not_base hsh hp hz)
    · rw [hsel2] at hz hbest
      exact best_unique hz hbest hzn

theorem containsAs_false {path : AsPath} {asn : Nat}
    (h : ∀ s ∈ path, ∀ a ∈ s.asns, a ≠ asn) : Bgp.AsPath.containsAs path asn = false := by
  unfold Bgp.AsPath.containsAs Bgp.AsSet.contains
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [Array.any_eq_true', Array.contains_iff_mem] at hc
  obtain ⟨s, hs, ha⟩ := hc
  exact h s hs asn ha rfl

theorem update_of_step {N : Network} {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input}
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    N.system.update v Y x = st := by
  show N.routers[v].update N.routers (N.states Y) x = st
  unfold Router.update
  rw [h]

theorem isCore_of_tier {N : Network} {c : Fin N.size} (h : tierOf N c = 2) : IsCore N c := by
  unfold tierOf at h
  unfold IsCore
  cases ht : tier (hostOf N c) with
  | none => rw [ht] at h; simp at h
  | some t => rw [ht] at h; simp at h; rw [h]

/-- A fed core outside `W` is ready after an update from a warm state. -/
theorem core_step {N : Network} (hsafe : safeB N = true) (hlive : liveB N = true)
    (hok : Policy.NF2.Network.stepCheck2 N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {W : List (Fin N.size)} (c : Fin N.size)
    (hfed : fedB N S c = true) (hcW : c ∉ W) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S W c x) (hY : ∀ k, Inv N p S k (Y k)) (hwarm : Warm N c (Y c)) :
    Ready N p c (N.system.update c Y x) := by
  obtain ⟨hshc, _, _⟩ := shape_of_safe hsafe hS c
  obtain ⟨st, hst, heq⟩ := Policy.NF2.update_ok N hok c Y x (announced_nextHop hx)
  have hinv := inv_step hsafe hS hp c Y x hx hY
  rw [heq] at hinv ⊢
  refine ready_of_cand hsafe hS hp hst hinv fun bp cands hbp hc => ?_
  simp only [fedB, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
    Array.all_eq_true'] at hfed
  obtain ⟨hne, hall⟩ := hfed
  -- a core: it has an external peer
  have hcore : IsCore N c := by
    apply isCore_of_tier
    cases hpe : N.routers[c].externalPeers.toList with
    | nil => exact absurd (Array.toList_eq_nil_iff.mp hpe) (by simpa using hne)
    | cons e _ =>
      have hmem : e ∈ N.routers[c].externalPeers.toList := by rw [hpe]; simp
      exact tier_of_external hshc (Array.mem_toList_iff.mp hmem)
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 hcore hcW
  cases hf : N.routers[c].externalPeers.find? (·.1 == a.1) with
  | none =>
    have := Array.find?_eq_none.mp hf e he
    simp [hea] at this
  | some e' =>
    have he' := Array.mem_of_find?_eq_some hf
    have he'a : e'.1 = a.1 := by simpa using Array.find?_some hf
    obtain ⟨network, asPath, communities, med, origin, hann⟩ := hx.1 a ha
    have hord := hx.2.1 a ha hap
    have hk := kbits_inOrder hS hord
    have hrun := hall e' he'
    cases hr : runPol N.routers[c].config e'.2.localEnd.af.importPolicy (S.map tenantTag) with
    | none => rw [hr] at hrun; cases hrun
    | some ab =>
      obtain ⟨acc, b⟩ := ab
      rw [hr] at hrun
      simp only at hrun
      subst hrun
      obtain ⟨n, pol, r, eff, hn, hpol, hm, hacc, _⟩ := runPol_spec hr
      have hpv := pfx_of_shape hshc hp
      rw [← hap] at hpv
      have hA : Agree ⟨N.routers[c].config, S.map tenantTag, false⟩
          (Bgp.policyContext N.routers[c].config e'.2 .in a.2) :=
        agree_policyContext rfl (cisco_of_shape hshc) hk hpv
      have hpol' : e'.2.localEnd.af.importPolicy.bind N.routers[c].config.routingPolicies.find? =
          some pol := by rw [hn]; exact hpol
      obtain ⟨attrs, hattrs, hpath⟩ : ∃ attrs, a.2.bgp = some attrs ∧ attrs.asPath = asPath :=
        ⟨_, by rw [hann]; rfl, rfl⟩
      have hloop : Bgp.AsPath.containsAs attrs.asPath e'.2.localAs = false := by
        rw [hpath]
        apply containsAs_false
        intro s hs asn has heq'
        have h1 := hord.2.2.2.2.2 s (by rw [hann]; exact hs) asn has
        have h2 := ((live_of hlive c).2 e' he').1
        rw [heq'] at h1
        exact absurd h2 (Nat.not_le.mpr h1)
      have hnh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
      have himp := importRoute_model hattrs hloop hnh hpol' hA hm
      rw [← hacc] at himp
      simp only [if_true] at himp
      have hres : resolvedIn (Rib.ofRoutes (Y c).main)
          (eff.apply a.2.communities (importBase e'.2 a.2 attrs a.1)) = true := by
        simp only [resolvedIn, EffD.apply, importBase]
        have : a.1 ∈ needIps N.routers[c] := by
          simp only [needIps, List.mem_append, List.mem_map, Array.mem_toList_iff]
          exact Or.inr ⟨e', he', he'a⟩
        simp [hwarm a.1 this]
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e' hf _ himp hres
      refine ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this]
      exact hap

theorem bitsFor_marks : ∀ S ∈ tenantSets, ∀ b : Bool,
    (S.map tenantTag ++ [externalTag] ++ (if b then [] else [downTag])).contains Bgp.noAdvertise
      = false ∧
    (S.map tenantTag ++ [externalTag] ++ (if b then [] else [downTag])).contains Bgp.noExport
      = false := by
  decide

theorem marks_of_kbits {S : List Nat} (hS : S ∈ tenantSets) {t : Nat} {r : Route}
    {attrs : BgpAttrs} (hr : r.bgp = some attrs) (hk : KBits r (bitsFor t S)) :
    attrs.communities.contains Bgp.noAdvertise = false ∧
      attrs.communities.contains Bgp.noExport = false := by
  have hc : r.communities = attrs.communities := by simp [Route.communities, hr]
  have h1 := hk Bgp.noAdvertise (by decide)
  have h2 := hk Bgp.noExport (by decide)
  rw [hc] at h1 h2
  have hb := bitsFor_marks S hS (decide (t = 2))
  unfold bitsFor at h1 h2
  by_cases ht : t = 2
  · simp only [ht, if_true, decide_true] at h1 h2 hb
    exact ⟨h1.trans hb.1, h2.trans hb.2⟩
  · simp only [ht, if_false, decide_false] at h1 h2 hb
    exact ⟨h1.trans hb.1, h2.trans hb.2⟩

/-- A router reading a ready neighbor over an open link is ready after an update from a warm
state. -/
theorem relay_step {N : Network} (hsafe : safeB N = true) (hlive : liveB N = true)
    (hok : Policy.NF2.Network.stepCheck2 N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {W : List (Fin N.size)} (u v : Fin N.size)
    (hopen : openB N S u v = true) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S W v x) (hY : ∀ k, Inv N p S k (Y k)) (hwarm : Warm N v (Y v))
    (hready : Ready N p u (Y u)) : Ready N p v (N.system.update v Y x) := by
  obtain ⟨hshv, hlinks, _⟩ := shape_of_safe hsafe hS v
  obtain ⟨hshu, _, _⟩ := shape_of_safe hsafe hS u
  obtain ⟨st, hst, heq⟩ := Policy.NF2.update_ok N hok v Y x (announced_nextHop hx)
  have hinv := inv_step hsafe hS hp v Y x hx hY
  rw [heq] at hinv ⊢
  refine ready_of_cand hsafe hS hp hst hinv fun bp cands hbp hc => ?_
  simp only [openB, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hopen
  obtain ⟨l, hl, hsu, hm⟩ := hopen
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs0 := hxs
  rw [states_eq Y (hsu ▸ u.isLt)] at hxs
  have hu' : (⟨l.sender, hsu ▸ u.isLt⟩ : Fin N.size) = u := Fin.ext hsu
  rw [hu'] at hxs
  obtain ⟨r, hr, hrn, hact⟩ := hready
  have hrok := hY u r (Or.inr (Or.inl hr)) hrn
  obtain ⟨hrb, hrnr, hrk, hras⟩ := hrok
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp (isBgp_parts hrb).1
  cases hrun : linkRun N v l (bitsFor (tierOf N u) S) with
  | none => rw [hrun] at hm; cases hm
  | some res =>
    cases res with
    | none => rw [hrun] at hm; cases hm
    | some b2 =>
      have hls := hlinks l hl
      obtain ⟨k, hk', hs, acc, b1, hr1, hrej, hacc⟩ := linkRun_spec hrun
      have hku := router_of_sender hsu hk'
      subst hku
      have hacc1 : acc = true := by
        cases acc
        · have := hrej rfl; cases this
        · rfl
      obtain ⟨acc2, b2', hr2, hrej2, hres⟩ := hacc hacc1
      have hacc2 : acc2 = true := by
        cases acc2
        · have := hrej2 rfl; cases this
        · rfl
      have hs' := hs
      simp only [sessionOkB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        Array.isEmpty_iff] at hs'
      obtain ⟨⟨⟨⟨heb, hsc⟩, hmode⟩, hadd⟩, hgen⟩ := hs'
      obtain ⟨hna, hne⟩ := marks_of_kbits hS hattrs hrk
      obtain ⟨pre, hpre⟩ := preExport_some hattrs heb hna hne (by rw [hmode]; rfl)
        (by rw [hmode]; decide)
      obtain ⟨n, pol, r', eff, hn, hpol, hm', hacc', hb1⟩ := runPol_spec hr1
      cases hn
      have hpu := pfx_of_shape hshu hp
      rw [← hrn] at hpu
      have hA : Agree ⟨N.routers[u].config, bitsFor (tierOf N u) S, false⟩
          (Bgp.policyContext N.routers[u].config l.session.reverse .out r) :=
        agree_policyContext rfl (cisco_of_shape hshu) hrk hpu
      have hexp := exportRoute_model hpre hpol hA hm'
      rw [← hacc', hacc1] at hexp
      simp only [if_true] at hexp
      obtain ⟨bpu, hbpu, _, _⟩ := (shape_of hshu).bgp
      have he1 := exports_mem hxs hbpu hadd hr hact hexp
      obtain ⟨_, he1n, he1nh, _, _, he1b, he1as, he1k⟩ :=
        export_facts hs (cisco_of_shape hshu) hrb hrk hpu hr1 hexp
      generalize Bgp.postExport l.session.reverse r.nextHopIp? (eff.apply r.communities pre) = e1
        at he1 he1n he1nh he1b he1as he1k
      obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp he1b
      -- the AS path does not loop back
      unfold linkSafeB at hls
      have hsf : senderFin N l = some u := by
        simp only [senderFin, hsu, u.isLt, dite_true]
      rw [hsf] at hls
      dsimp only at hls
      rw [hrun] at hls
      dsimp only at hls
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hls
      obtain ⟨_, has⟩ := hls
      have hpath : a1.asPath = #[AsSet.single l.session.remoteAs] ++ r.asPath := by
        have : e1.asPath = a1.asPath := by simp [Route.asPath, ha1]
        rw [← this, he1as]; rfl
      have hloop : Bgp.AsPath.containsAs a1.asPath l.session.localAs = false := by
        apply containsAs_false
        rw [hpath]
        intro seg hseg asn hasn heqa
        simp only [Array.mem_append, Array.mem_singleton] at hseg
        rcases hseg with rfl | hseg
        · simp only [AsSet.single, Array.mem_singleton] at hasn
          subst hasn
          rcases has with ⟨⟨⟨⟨_, _⟩, h1⟩, _⟩, h3⟩ | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h4⟩
          · rw [heqa] at h1; exact absurd h1 (Nat.not_le.mpr h3)
          · exact h4 heqa.symm
        · have := hras seg hseg asn hasn
          rcases has with ⟨⟨⟨⟨hu2, _⟩, _⟩, h2⟩, _⟩ | ⟨⟨⟨⟨hu1, _⟩, h2⟩, h3⟩, _⟩
          · have h5 := this.1 hu2
            rw [heqa] at h5
            exact absurd h2 (Nat.not_le.mpr h5)
          · rw [heqa] at this
            rcases this.2 hu1 with h | h
            · exact absurd h2 (Nat.not_le.mpr h)
            · exact absurd h (Nat.not_le.mpr h3)
      obtain ⟨n2, pol2, r2, eff2, hn2, hpol2, hm2, hacc2', _⟩ := runPol_spec hr2
      have hpv := pfx_of_shape hshv hp
      rw [← hrn, ← he1n] at hpv
      have hA2 : Agree ⟨N.routers[v.val].config, b1, false⟩
          (Bgp.policyContext N.routers[v.val].config l.session .in e1) :=
        agree_policyContext rfl (cisco_of_shape hshv) he1k hpv
      have hpol2' : l.session.localEnd.af.importPolicy.bind
          N.routers[v.val].config.routingPolicies.find? = some pol2 := by rw [hn2]; exact hpol2
      have hnh : e1.nextHopIp? = some l.session.reverse.localIp := by
        simp [Route.nextHopIp?, he1nh]
      have himp := importRoute_model ha1 hloop hnh hpol2' hA2 hm2
      rw [← hacc2', hacc2] at himp
      simp only [if_true] at himp
      have hres : resolvedIn (Rib.ofRoutes (Y v).main)
          (eff2.apply e1.communities (importBase l.session e1 a1 l.session.reverse.localIp)) =
            true := by
        simp only [resolvedIn, EffD.apply, importBase]
        have : l.session.reverse.localIp ∈ needIps N.routers[v] := by
          simp only [needIps, List.mem_append, List.mem_map, Array.mem_toList_iff]
          exact Or.inl ⟨l, hl, rfl⟩
        simp [hwarm _ this]
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 e1 he1 _ himp hres
      refine ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this]
      show e1.network = p
      rw [he1n, hrn]

end FatTreeProof
