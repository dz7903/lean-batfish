import experiments.fattree.runs.trial.Cands

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

def len (r : Route) : Nat := AsPath.length r.asPath

def segTier (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tierOfAs N a
  | _, _ => none

def pt (i : Nat) (r : Route) : Option (List Nat) := do
  let ts ← r.asPath.toList.reverse.mapM segTier
  let t ← tierN i
  pure (ts ++ [t])

theorem hostOf_eq (M : Network) (i : Fin M.size) :
    hostOf M i = (M.routers[i.val]!).config.hostname := by
  simp only [hostOf]; rw [getElem!_pos M.routers i.val i.isLt]; rfl

theorem pathTiers_eq (i : Fin N.size) (r : Route) : pathTiers N i r = pt i.val r := by
  have : hostOf N i = host i.val := by rw [hostOf_eq N i]; simp only [host, rtr]
  simp only [pathTiers, pt, tierN, this]
  rfl

structure Basic (i : Nat) (r : Route) : Prop where
  gen : r.generated = false
  comm : CommOk r
  some_ : r.bgp.isSome = true
  le : dist i ≤ len r
  tight : len r = dist i → pt i r = some (T i) ∧ ∀ s ∈ r.asPath, ∀ a ∈ s.asns, dOfAs a < dist i

/-- What a route for the destination is like at router `i`. -/
structure Good (i : Nat) (r : Route) : Prop where
  basic : Basic i r
  orig : i = e00 → y0B r = true
  recv : i ≠ e00 → Bgp.AsPath.containsAs r.asPath A0 = true ∧ r.protocol = .bgp ∧
    (r.bgp.getD {}).weight = 0 ∧ (r.bgp.getD {}).localPreference = 100 ∧
    (r.bgp.getD {}).originMechanism = .learned ∧ r.nonRouting = false

def Inv (i : Nat) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgp, r.network = dst → Good i r) ∧ (∀ r ∈ x.bgpBest, r.network = dst → Good i r) ∧
  (∀ r ∈ x.main, r.network = dst → r ∈ (rtr i).base ∨ r.isBgpRoute = true) ∧ AllFwd x

theorem inv_empty (i : Nat) : Inv i {} := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp [AllFwd, Every, RouterState.routes]

theorem tierN_e00 : tierN e00 = some 0 := by native_decide
theorem T_e00 : T e00 = [0] := by native_decide
theorem dist_e00 : dist e00 = 0 := by native_decide

theorem y0_basic {y : Route} (h : y0B y = true) : Basic e00 y := by
  simp only [y0B, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.isEmpty_iff,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hl : len y = 0 := by simp [len, h3, AsPath.length]
  refine ⟨h2, ⟨h6, h7⟩, h5, by rw [dist_e00]; exact Nat.zero_le _, fun _ => ⟨?_, ?_⟩⟩
  · simp [pt, h3, tierN_e00, T_e00]
  · intro s hs; rw [h3] at hs; simp at hs

theorem length_cons (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp [AsPath.length, AsSet.single, Array.filter_append]
  omega

theorem containsAs_append (a b : AsPath) (x : Nat) :
    Bgp.AsPath.containsAs (a ++ b) x = (Bgp.AsPath.containsAs a x || Bgp.AsPath.containsAs b x) := by
  simp [Bgp.AsPath.containsAs, Array.any_append]

theorem containsAs_single (a x : Nat) :
    Bgp.AsPath.containsAs #[AsSet.single a] x = (a == x) := by
  by_cases h : a = x
  · subst h; simp [Bgp.AsPath.containsAs, AsSet.single, Bgp.AsSet.contains]
  · have h' : ¬ x = a := fun e => h e.symm
    simp [Bgp.AsPath.containsAs, AsSet.single, Bgp.AsSet.contains, h, h']

/-- A received route is good when the route it came from was. -/
theorem recv_good {i : Nat} {l : BgpLink} (hl : LinkFacts i l) {r y : Route}
    (hr : Good l.sender r) (hy : Received l r y) : Good i y := by
  have hbr := hr.basic
  by_cases hie : i = e00
  · exfalso
    have hk : l.sender ≠ e00 := by rw [← hie]; exact hl.ne
    have hc := (hr.recv hk).1
    have hloop := hy.noLoop
    rw [hy.asPath, hl.a0i.mpr hie, containsAs_append, hc, Bool.or_true] at hloop
    cases hloop
  · have hlen : len y = len r + 1 := by simp only [len, hy.asPath, length_cons]
    refine ⟨⟨by rw [hy.generated, hbr.gen], hy.comm, hy.some_, ?_, ?_⟩, fun h => absurd h hie, ?_⟩
    · rw [hlen]; exact Nat.le_trans hl.dle (Nat.add_le_add_right hbr.le 1)
    · intro ht
      have hdi : dist i = dist l.sender + 1 := by
        have := hl.dle; have := hbr.le; omega
      have hrt : len r = dist l.sender := by omega
      obtain ⟨hpt, has⟩ := hbr.tight hrt
      obtain ⟨ti, hti, hT⟩ := hl.dT hdi
      refine ⟨?_, ?_⟩
      · have hseg : segTier (AsSet.single l.session.reverse.localAs) = tierN l.sender := by
          simp [segTier, AsSet.single, hl.tas]
        simp only [pt] at hpt ⊢
        rw [hy.asPath]
        simp only [Array.toList_append, List.reverse_append, List.mapM_append]
        cases hm : r.asPath.toList.reverse.mapM segTier with
        | none => rw [hm] at hpt; cases hpt
        | some ts =>
          rw [hm] at hpt
          cases htk : tierN l.sender with
          | none => rw [htk] at hpt; cases hpt
          | some tk =>
            rw [htk] at hpt
            simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at hpt
            simp [hseg, htk, hti, ← hT, ← hpt]
      · intro s hs a ha
        rw [hy.asPath] at hs
        rcases Array.mem_append.mp hs with hs | hs
        · simp [AsSet.single] at hs
          subst hs
          simp at ha
          rw [ha, hl.das]; omega
        · have := has s hs a ha; omega
    · intro _
      refine ⟨?_, hy.protocol, hy.weight, hy.lp, hy.mech, hy.nonRouting⟩
      rw [hy.asPath, containsAs_append]
      by_cases hk : l.sender = e00
      · rw [containsAs_single, hl.a0k.mpr hk]; simp
      · rw [(hr.recv hk).1, Bool.or_true]


theorem rtr_def (k : Nat) : rtr k = N.routers[k]! := rfl

theorem routers_fin_gen (M : Network) (i : Fin M.size) : M.routers[i] = M.routers[i.val]! := by
  rw [getElem!_pos M.routers i.val i.isLt]; rfl


theorem states_lt_gen (M : Network) (Y : Fin M.size → RouterState) {k : Nat} (hk : k < M.size) :
    M.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem states_lt (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := states_lt_gen N Y hk

theorem states_ge_gen (M : Network) (Y : Fin M.size → RouterState) {k : Nat} (hk : ¬ k < M.size) :
    M.states Y k = {} := by
  simp [Network.states, hk]

theorem size_N : N.size = 500 := size_eq

/-- What an update of router `i` computes. -/
theorem step_facts {i : Nat} (hi : i < 500) {X : Nat → RouterState} {st : RouterState}
    (h : (rtr i).step N.routers X #[] = .ok st) :
    ∃ p cands, (rtr i).bgp = some p ∧
      (rtr i).bgpCandidates N.routers p X (X i) (Rib.ofRoutes (X i).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X i).main) (X i).bgp cands ∧
      st.main = mainRib ((rtr i).base ++
        (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  have hf := routerFacts hi
  obtain ⟨p, hp, _⟩ := hf.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  rw [hf.index] at hospf hisis hbgp hstat hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hc, hsel, ?_⟩
  rw [hmain]
  have h1 : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [hf.stat] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    exact hstat
  have h2 : gens = #[] := by
    unfold Router.generated at hgens
    rw [hf.gen] at hgens
    simp [pure, Except.pure] at hgens
    exact hgens
  have h3 : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    rw [hf.ospf] at hospf
    simp [pure, Except.pure] at hospf
    rw [← hospf]
  have h4 : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    rw [hf.isis] at hisis
    simp [pure, Except.pure] at hisis
    rw [← hisis]
  rw [h1, h2, h3, h4, hp]
  simp

theorem inv_step {i : Nat} (hi : i < 500) {X : Nat → RouterState} (hX : ∀ k, Inv k (X k))
    {st : RouterState} (h : (rtr i).step N.routers X #[] = .ok st) : Inv i st := by
  have hf := routerFacts hi
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_facts hi h
  have hgood : ∀ r ∈ cands, r.network = dst → Good i r := by
    intro r hr hrd
    rcases cand_class hi hp hc (hX i).2.2.1 hr hrd with ⟨hie, hy0⟩ | ⟨l, hl, r', hr', x, hx, hy⟩
    · subst hie
      exact ⟨y0_basic hy0, fun _ => hy0, fun h => absurd rfl h⟩
    · have hlf := hf.links l hl
      have hrec := received_spec hlf hx hy
      have hr'd : r'.network = dst := by rw [← hrec.network]; exact hrd
      exact recv_good hlf ((hX l.sender).2.1 r' hr' hr'd) hrec
  have hbgp : ∀ r ∈ st.bgp, r.network = dst → Good i r := fun r hr hrd =>
    hgood r (mem_selectBgp (Or.inl (by rw [← congrArg Prod.fst hsel]; exact hr))) hrd
  have hbest : ∀ r ∈ st.bgpBest, r.network = dst → Good i r := fun r hr hrd =>
    hgood r (mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hsel]; exact hr))) hrd
  refine ⟨hbgp, hbest, ?_, ?_⟩
  · intro r hr hrd
    rw [hmain] at hr
    have hr := mem_mainRib hr
    rcases Array.mem_append.mp hr with hr | hr
    · exact Or.inl hr
    · right
      have hr := (Array.mem_filter.mp hr).1
      have hg : Good i r := by
        rcases mem_exposed hr with hr | hr
        · exact hbgp r hr hrd
        · exact hbest r hr hrd
      simp [Route.isBgpRoute, hg.basic.some_, hg.basic.gen]
  · refine step_fwd h hf.fwd (fun k => (hX k).2.2.2) (by simp)

/-- The invariant holds at every time. -/
theorem inv_update (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv k.val (Y k)) : Inv i.val (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N stepCheck_ok i Y #[] (by simp)
  rw [heq]
  rw [routers_fin_gen N i, ← rtr_def] at hst
  have hi : i.val < 500 := size_N ▸ i.isLt
  refine inv_step hi (fun k => ?_) hst
  by_cases hk : k < N.size
  · rw [states_lt Y hk]; exact hY ⟨k, hk⟩
  · rw [states_ge_gen N Y hk]; exact inv_empty k

end FatTree.Plain.K20.Proof
