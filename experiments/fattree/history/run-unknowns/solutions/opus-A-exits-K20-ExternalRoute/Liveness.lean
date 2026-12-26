import experiments.fattree.runs.trial.Invariant
import experiments.fattree.runs.trial.StepOk2

/-!
# Liveness: every edge router ends up with a route for the prefix
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning LeanBatfish.Theory

set_option maxHeartbeats 2000000

/-! ## Runs -/

section
variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X0 : S.States)

theorem run_succ (t : Nat) (i : Fin n) : S.run ψ env X0 (t + 1) i =
    if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X0 t i := by
  rw [System.run]

/-- A property that every update after `T` establishes holds from some time on, when the router
updates infinitely often. -/
theorem eventually_of_updates (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true)
    (Q : S.State → Prop) (T : Nat)
    (h : ∀ t, T ≤ t → ψ.active (t + 1) i = true → Q (S.run ψ env X0 (t + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X0 t i) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases heq : t1 = t + 1
    · subst heq
      exact h t (by omega) hact
    · have ih := ih (by omega)
      rw [run_succ]
      split
      · rename_i ha
        have := h t (by omega) ha
        rwa [run_succ, if_pos ha] at this
      · exact ih

end

/-- A finite maximum. -/
def maxOver {n : Nat} (f : Fin n → Nat) : Nat := (List.finRange n).foldl (fun m i => max m (f i)) 0

theorem le_foldl_max {n : Nat} (f : Fin n → Nat) (l : List (Fin n)) (m : Nat) :
    m ≤ l.foldl (fun m i => max m (f i)) m ∧ ∀ i ∈ l, f i ≤ l.foldl (fun m i => max m (f i)) m := by
  induction l generalizing m with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max m (f a))
    refine ⟨by omega, fun i hi => ?_⟩
    rcases hi with rfl | hi
    · omega
    · exact h2 i hi

theorem le_maxOver {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ maxOver f :=
  (le_foldl_max f _ 0).2 i (List.mem_finRange i)

/-! ## The shape of an update -/

theorem bestAt_network {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {q : Prefix}
    {x : Route} (h : bestAt st main old cands q = some x) : x.network = q :=
  (arrivalOrder_network (mem_keepBest (mem_bestPath h))).2

theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (h : x.network = y.network) : x = y := by
  obtain ⟨qx, _, hqx⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨qy, _, hqy⟩ := (selectBgp_best st main old cands).2 y hy
  have h1 := bestAt_network hqx
  have h2 := bestAt_network hqy
  have : qx = qy := by rw [← h1, ← h2, h]
  subst this
  rw [hqx] at hqy
  exact Option.some.inj hqy

/-- What an update of a router of the fat tree is made of. -/
theorem step_shape {N : Network} (hN : netCheck N = true) (i : Fin N.size)
    {Y : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : N.routers[i].step N.routers Y x = .ok st) :
    ∃ p0 cands, N.routers[i].bgp = some p0 ∧
      N.routers[i].bgpCandidates N.routers p0 Y (Y i) (Rib.ofRoutes (Y i).main) x = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 ∧
      st.main = mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have hF := routerFacts (routerOk_of hN i)
  obtain ⟨p0, hp0, hagg, hmp⟩ := procOk_some hF.proc
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp0 hbgp
  rw [hF.index] at hcands hsel
  refine ⟨p0, cands, hp0, hcands, by rw [← hsel], ?_⟩
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [hF.statics] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens
    rw [hF.gens] at hgens
    simpa [pure, Except.pure] using hgens.symm
  have hospf' : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    rw [hF.ospf] at hospf
    simp only [pure, Except.pure, Except.ok.injEq] at hospf
    rw [← hospf]
  have hisis' : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    rw [hF.isis] at hisis
    simp only [pure, Except.pure, Except.ok.injEq] at hisis
    rw [← hisis]
  rw [hmain, hstat', hgens', hospf', hisis', hp0]
  simp only [Array.append_empty, exposed, hmp, Bool.not_false, if_true]

/-- After an update, a router's connected routes resolve the addresses they cover. -/
theorem boot {N : Network} (hN : netCheck N = true) (i : Fin N.size)
    {Y : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : N.routers[i].step N.routers Y x = .ok st) {ip : Ip}
    (hc : coversIp N.routers[i] ip = true) : Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
  obtain ⟨_, _, _, _, _, hmain⟩ := step_shape hN i hst
  simp only [coversIp, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨b, hb, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := hc
  have hmem : b ∈ mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
    unfold mainRib LeanBatfish.bestBy
    refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr
      ⟨Array.mem_append_left _ hb, by simp [hnr]⟩, ?_⟩)
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    intro y _
    right
    simp [Rib.morePreferred, Rib.mainPreference, ha, hm]
  rw [hmain]
  exact resolvable_mainRib hmem hnf b.network.len.isLt hnet

/-! ## A route for the prefix, active -/

def HasP (p : Prefix) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = p ∧ (Rib.ofRoutes x.main).isActive r = true

/-- An update with a candidate for the prefix gives an active best route for it. -/
theorem hasP_of_cand {N : Network} (hN : netCheck N = true) (i : Fin N.size) {S : List Nat}
    {p : Prefix} (hp : External p) {Y : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : N.routers[i].step N.routers Y x = .ok st) {p0 : BgpProcess} {cands : Array Route}
    (hp0 : N.routers[i].bgp = some p0)
    (hc : N.routers[i].bgpCandidates N.routers p0 Y (Y i) (Rib.ofRoutes (Y i).main) x = .ok cands)
    (hinv : InvR (tierOf N.routers[i]) S p st) {y : Route} (hy : y ∈ cands) (hyp : y.network = p) :
    HasP p st := by
  have hF := routerFacts (routerOk_of hN i)
  obtain ⟨p1, cands1, hp1, hc1, hbest, hmain⟩ := step_shape hN i hst
  rw [hp0] at hp1; cases hp1
  rw [hc] at hc1; cases hc1
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
  rw [← hbest] at hb
  rw [hyp] at hbn
  have hgood := hinv b (Or.inr (Or.inl hb)) hbn
  refine ⟨b, hb, hbn, ?_⟩
  rw [hmain]
  apply isActive_mainRib
  apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.2 ⟨hb, by simp [hgood.nr]⟩))
    hgood.nr
  intro y' hy' hy'n _
  rcases Array.mem_append.1 hy' with hy' | hy'
  · exact absurd (hy'n.trans hbn) (fabric_ne hp (hF.base y' hy'))
  · have hy' := (Array.mem_filter.1 hy').1
    rw [hbest] at hy' hb
    exact selectBgp_unique hy' hb hy'n

section Run

variable {N : Network} (hN : netCheck N = true) (hsc : N.stepCheckV2 = true)
  {S S' : List Nat} (hS' : S' ∈ masks) (hSS : tenants S = tenants S') {p : Prefix}
  (hp : External p) (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
  (henv : ∀ t i, Announced N p S [] i (env t i))

include hN hS' hSS hp henv in
theorem inv_run : ∀ t (i : Fin N.size),
    InvR (tierOf N.routers[i]) S p (N.system.run ψ env N.init t i) :=
  System.run_invariant_adm N.system (Announced N p S []) (fun i x => InvR (tierOf N.routers[i]) S p x)
    N.init (fun _ => invR_empty _ _ _)
    (fun i Y x hx hY => step_inv hN hS' hSS hp i Y x hx hY) ψ env henv

include hsc henv in
/-- An update at `t + 1`. -/
theorem act (t : Nat) (i : Fin N.size) (ha : ψ.active (t + 1) i = true) :
    ∃ st, N.routers[i].step N.routers
        (N.states fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) = .ok st ∧
      N.system.run ψ env N.init (t + 1) i = st := by
  have hx : ∀ a ∈ (show Input from env (t + 1) i), a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨_, _, _, _, _, h⟩ := (henv (t + 1) i).1 a ha
    rw [h]; simp [announcement, Route.nextHopIp?]
  obtain ⟨st, hst, hu⟩ := update_okV2 N hsc i _ (env (t + 1) i) hx
  refine ⟨st, hst, ?_⟩
  have h := run_succ N.system ψ env N.init t i
  rw [if_pos ha] at h
  exact h.trans hu

def Booted (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ ip, coversIp N.routers[i] ip = true → Bgp.resolvable (Rib.ofRoutes x.main) ip = true

include hN hsc henv hψ in
theorem booted (i : Fin N.size) : ∃ T, ∀ t, T ≤ t → Booted N i (N.system.run ψ env N.init t i) := by
  refine eventually_of_updates N.system ψ env N.init (hψ.1 i) _ 0 fun t _ ha => ?_
  obtain ⟨st, hst, heq⟩ := act hsc ψ env henv t i ha
  rw [heq]
  intro ip hc
  exact boot hN i hst hc

theorem isCore_of {N : Network} {c : Fin N.size} (h : tierOf N.routers[c] = 2) : IsCore N c := by
  unfold IsCore hostOf
  unfold tierOf at h
  cases ht : tier N.routers[c].config.hostname with
  | none => rw [ht] at h; simp at h
  | some v => rw [ht] at h; simp at h; rw [h]

include hN hsc hS' hSS hp hψ henv in
/-- **A core ends up with an active route for the prefix.** -/
theorem core_live (c : Fin N.size) (hc : coreOk S' N.routers[c] = true) :
    ∃ T, ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t c) := by
  have hF := routerFacts (routerOk_of hN c)
  simp only [coreOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.all_eq_true'] at hc
  obtain ⟨⟨htier, _⟩, hwan⟩ := hc
  obtain ⟨Tb, hTb⟩ := booted hN hsc ψ hψ env henv c
  obtain ⟨T1, hT1⟩ := hψ.2 c c Tb
  refine eventually_of_updates N.system ψ env N.init (hψ.1 c) _ T1 fun t ht ha => ?_
  obtain ⟨st, hst, heq⟩ := act hsc ψ env henv t c ha
  have hinv := inv_run hN hS' hSS hp ψ env henv (t + 1) c
  rw [heq] at hinv ⊢
  obtain ⟨p0, cands, hp0, hcands, _, _⟩ := step_shape hN c hst
  have hcc : N.states (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) c k) k) c =
      N.system.run ψ env N.init (ψ.dataTime (t + 1) c c) c := states_eq _ c.isLt
  have hold : Booted N c (N.states (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) c k) k) c) := by
    rw [hcc]; exact hTb _ (hT1 (t + 1) (by omega))
  obtain ⟨a, ha, hap, e, he, hea⟩ := (henv (t + 1) c).2.2 (isCore_of htier) (by simp)
  have hfs : ((show Input from env (t + 1) c) |> fun _ =>
      (N.routers[c].externalPeers.find? (·.1 == a.1)).isSome) = true :=
    Array.find?_isSome.2 ⟨e, he, by simp [hea]⟩
  obtain ⟨e', hfind⟩ := Option.isSome_iff_exists.1 hfs
  have he'1 : e'.1 = a.1 := by simpa using Array.find?_some hfind
  have he' : e' ∈ N.routers[c].externalPeers := Array.mem_of_find?_eq_some hfind
  rcases hF.ext with hnil | ⟨_, hext⟩
  · rw [hnil] at he'; simp at he'
  have hx := hext e' he'
  simp only [extOk, Bool.and_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨heb, hloc⟩, hcov⟩ := hx
  have hw := hwan e' he'
  rw [← wanCheck_congr hSS] at hw
  obtain ⟨z, hz, hzn, hznh⟩ := wan_accept hw heb hF.uo hloc hp ((henv (t + 1) c).1 a ha) hap
    ((henv (t + 1) c).2.1 a ha hap)
  have hres : resolvedIn (Rib.ofRoutes (N.states (fun k =>
      N.system.run ψ env N.init (ψ.dataTime (t + 1) c k) k) c).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [← he'1]
    exact hold _ hcov
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hcands).1 a ha e' hfind z hz hres
  have hyn : y.network = p := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, hzn]
  exact hasP_of_cand hN c hp hst hp0 hcands hinv hy hyn

include hN hsc hS' hSS hp hψ henv in
/-- **Over an open link, a router gets an active route for the prefix from a neighbor that
has one.** -/
theorem hop_live (i : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[i].bgpLinks)
    (hlt : l.sender < N.size) (hhop : hopOk S' N.routers[l.sender]! N.routers[i] l = true)
    (hk : ∃ T, ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t ⟨l.sender, hlt⟩)) :
    ∃ T, ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t i) := by
  have hF := routerFacts (routerOk_of hN i)
  have hlk := hF.links l hl
  simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.isEmpty_iff] at hlk
  obtain ⟨⟨⟨_, hfacts⟩, hadd⟩, _⟩ := hlk
  simp only [hopOk, Bool.and_eq_true] at hhop
  obtain ⟨⟨hlc, hloop⟩, hcov⟩ := hhop
  rw [← linkCheck_congr hSS] at hlc
  obtain ⟨Tk, hTk⟩ := hk
  obtain ⟨Tb, hTb⟩ := booted hN hsc ψ hψ env henv i
  obtain ⟨T2, hT2⟩ := hψ.2 i ⟨l.sender, hlt⟩ Tk
  obtain ⟨T3, hT3⟩ := hψ.2 i i Tb
  refine eventually_of_updates N.system ψ env N.init (hψ.1 i) _ (max T2 T3) fun t ht ha => ?_
  obtain ⟨st, hst, heq⟩ := act hsc ψ env henv t i ha
  have hinv := inv_run hN hS' hSS hp ψ env henv (t + 1) i
  rw [heq] at hinv ⊢
  obtain ⟨p0, cands, hp0, hcands, _, _⟩ := step_shape hN i hst
  have hii : N.states (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) i =
      N.system.run ψ env N.init (ψ.dataTime (t + 1) i i) i := states_eq _ i.isLt
  have hold : Booted N i (N.states (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) i) := by
    rw [hii]; exact hTb _ (hT3 (t + 1) (by omega))
  have hks : N.states (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) l.sender =
      N.system.run ψ env N.init (ψ.dataTime (t + 1) i ⟨l.sender, hlt⟩) ⟨l.sender, hlt⟩ :=
    states_eq _ hlt
  obtain ⟨r, hr, hrn, hact⟩ := hTk _ (hT2 (t + 1) (by omega))
  have hgood : Good (tierOf N.routers[l.sender]!) S r := by
    have := inv_run hN hS' hSS hp ψ env henv _ ⟨l.sender, hlt⟩ r (Or.inr (Or.inl hr)) hrn
    rwa [getElem!_pos N.routers l.sender hlt]
  obtain ⟨y, z, hexp, himp, hzn, hznh⟩ := link_accept hlc hfacts hloop hgood
  have hk' : N.routers[l.sender]? = some N.routers[l.sender]! := by
    rw [Array.getElem?_eq_getElem hlt, getElem!_pos N.routers l.sender hlt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk'
  have hFk := routerFacts (routerOk_of hN ⟨l.sender, hlt⟩)
  obtain ⟨pk, hpk, _, _⟩ := procOk_some hFk.proc
  have hpk : N.routers[l.sender]!.bgp = some pk := by
    rw [getElem!_pos N.routers l.sender hlt]; exact hpk
  rw [hks] at hxs
  have hyxs := exports_mem hxs hpk hadd hr hact hexp
  have hres : resolvedIn (Rib.ofRoutes (N.states (fun k =>
      N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) i).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    exact hold _ hcov
  rw [← hks] at hxs
  obtain ⟨y', hy', hsk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk' xs hxs y hyxs z himp hres
  have hyn : y'.network = p := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, hzn, hrn]
  exact hasP_of_cand hN i hp hst hp0 hcands hinv hy' hyn

include hN hsc hS' hSS hp hψ henv in
/-- **Every edge router ends up with an active route for the prefix.** -/
theorem edge_live (e : Fin N.size) (he : tierOf N.routers[e] = 0) :
    ∃ T, ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t e) := by
  have hE := edgeOk_of hN hS' e he
  simp only [edgeOk, Array.any_eq_true', Bool.and_eq_true] at hE
  obtain ⟨l, hl, haggr, hhop⟩ := hE
  have hF := routerFacts (routerOk_of hN e)
  have hlt : l.sender < N.size := by
    have := hF.links l hl
    simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  rw [getElem!_pos N.routers l.sender hlt] at haggr
  simp only [aggrOk, Array.any_eq_true', Bool.and_eq_true] at haggr
  obtain ⟨l', hl', hcore, hhop'⟩ := haggr
  have hFa := routerFacts (routerOk_of hN ⟨l.sender, hlt⟩)
  have hlt' : l'.sender < N.size := by
    have := hFa.links l' hl'
    simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  rw [getElem!_pos N.routers l'.sender hlt'] at hcore
  have hc := core_live hN hsc hS' hSS hp ψ hψ env henv ⟨l'.sender, hlt'⟩ hcore
  have ha := hop_live hN hsc hS' hSS hp ψ hψ env henv ⟨l.sender, hlt⟩ l' hl' hlt' hhop' hc
  exact hop_live hN hsc hS' hSS hp ψ hψ env henv e l hl hlt
    (by rw [getElem!_pos N.routers l.sender hlt]; rw [getElem!_pos N.routers l.sender hlt] at hhop;
        exact hhop) ha

end Run

end FatTree.Proof
