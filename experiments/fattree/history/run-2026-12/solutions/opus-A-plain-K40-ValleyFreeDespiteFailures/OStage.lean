import experiments.fattree.runs.trial.Stage

/-! Updates of `edge0_0`, and the connected routes every update installs. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

theorem foldl_net {x : Route} {f : Array Route → Route → Array Route}
    (hA : ∀ acc a, ∃ y ∈ f acc a, y.network = a.network)
    (hB : ∀ acc a, ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a l ih =>
    intro acc h
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hA acc x)
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := hB acc a y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net ?_ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc a
    simp only []
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · refine ⟨a, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        have hs : i < (acc.setIfInBounds i a).size := by simpa using hlt
        have := Array.getElem_mem hs
        rwa [Array.getElem_setIfInBounds_self] at this
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
  · intro acc a y hy
    simp only []
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · simp only [Array.set!_eq_setIfInBounds]
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hji : i = j
        · subst hji
          have hs : i < (acc.setIfInBounds i a).size := by simpa using hlt
          have := Array.getElem_mem hs
          rw [Array.getElem_setIfInBounds_self] at this
          exact ⟨a, this, hpi.1.symm⟩
        · have hs : j < (acc.setIfInBounds i a).size := by simpa using hj
          have := Array.getElem_mem hs
          rw [Array.getElem_setIfInBounds_ne hj hji] at this
          exact ⟨_, this, rfl⟩
      · exact ⟨y, hy, rfl⟩

/-- After any update, the next hop of every session resolves. -/
theorem conn_update (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (i : Fin network.size) :
    ∀ l ∈ (network.routers[(i : Nat)]).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes (network.system.update i Y #[]).main) l.session.remoteIp = true := by
  intro l hl
  have hinv := inv_update Y hY i
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [heq] at hinv ⊢
  simp only [Fin.getElem_fin] at hst
  have rf := rfacts i.isLt
  have hlf := lfacts (rf.links l hl)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨y, hy, hyn, hynr⟩ := hlf.conn
  have hfm := (AllFwd.tables hinv.1).1
  rw [hmain] at hfm ⊢
  have key : ∀ rs : Array Route, y ∈ rs → Every Fwd (mainRib rs) →
      Bgp.resolvable (Rib.ofRoutes (mainRib rs)) l.session.remoteIp = true := by
    intro rs hyrs hf
    obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (p := Prefix.make l.session.remoteIp ⟨31, by decide⟩)
      ⟨y, hyrs, hyn, hynr⟩
    exact resolvable_mainRib hy' (hf y' hy') (by decide) hy'n
  exact key _ (by simp [hy]) hfm

/-- After any update, `edge0_0` has a main-RIB route for the destination. -/
theorem omain_update (Y : Fin network.size → RouterState) (i : Fin network.size) (hi : (i : Nat) = oIdx) :
    ∃ y ∈ (network.system.update i Y #[]).main, y.network = dst := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [heq]
  simp only [Fin.getElem_fin] at hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hck : oCheckR network.routers[(i : Nat)] = true := by
    obtain ⟨n, hn⟩ := i
    simp only at hi
    subst hi
    exact o_check
  obtain ⟨p, pol, hp, hpol, ⟨y, hy, hyd⟩, hall⟩ := oFactsR hck
  rw [hmain]
  have key : ∀ rs : Array Route, y ∈ rs → ∃ y' ∈ mainRib rs, y'.network = dst := fun rs h =>
    mainRib_nonempty ⟨y, h, hyd, (hall y hy hyd).2.1⟩
  exact key _ (by simp [hy])


/-- **An update of `edge0_0`** that reads a main RIB with a route for the destination selects
routes for it, all with an empty AS path. -/
theorem o_stage (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (i : Fin network.size) (hi : (i : Nat) = oIdx) (hm : ∃ y ∈ (Y i).main, y.network = dst) :
    Stage i (network.system.update i Y #[]) := by
  have hinv := inv_update Y hY i
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [heq] at hinv ⊢
  simp only [Fin.getElem_fin] at hst
  have rf := rfacts i.isLt
  have hck : oCheckR network.routers[(i : Nat)] = true := by
    obtain ⟨n, hn⟩ := i
    simp only at hi
    subst hi
    exact o_check
  refine ⟨?_, fun r hr hrd => ?_⟩
  · obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨p, hp, _, _, hind⟩ := rf.bgp
    obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
    have hbest := congrArg Prod.snd hres
    simp only at hbest
    obtain ⟨p', pol, hp', hpol, _, hall⟩ := oFactsR hck
    rw [hp] at hp'; cases hp'
    obtain ⟨y, hy, hyd⟩ := hm
    have hold : network.states Y (network.routers[(i : Nat)]).index = Y i := by
      rw [rf.index, states_eq Y i.isLt]
    have hyb : y ∈ network.routers[(i : Nat)].base := by
      have := (hY i).2.2.2 y hy hyd
      rw [if_pos hi, getElem!_eq i.isLt] at this
      exact this
    obtain ⟨_, _, z, hz⟩ := hall y hyb hyd
    have hzd : z.network = dst := by rw [redistribute_network hz, hyd]
    -- the originated route is a candidate
    rw [hold] at hc hbest
    have hc' := hc
    unfold Router.bgpCandidates at hc'
    obtain ⟨originated, horig, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    simp only [pure, Except.pure, Except.ok.injEq] at hc'
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if network.routers[(i : Nat)].config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    simp only [hpol] at hzs
    have hzin : z ∈ zs := collect_mem hzs (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
    have hzo : z ∈ originated := collect_mem horig hmem (by simp only [hpol]; exact hzs) hzin
    obtain ⟨w, hw, hwd⟩ := localBest_net (p := p) hzo
    have hcm' : ∃ c ∈ cands, sourceKey c = sourceKey w := by
      rw [← hc']
      exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hw))
    obtain ⟨c, hcm, hck⟩ := hcm'
    have hcd : c.network = dst := by
      simp only [sourceKey, Prod.mk.injEq] at hck
      rw [hck.1, hwd, hzd]
    obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hcm
    exact ⟨b, by rw [hbest]; exact hb, by rw [hbd, hcd]⟩
  · have hg := hinv.2.2.1 r hr hrd
    unfold Good at hg
    rw [if_pos hi] at hg
    obtain ⟨a, ha, hpa, _⟩ := origRoutes_facts hg
    rw [hi, dist_o, Route.asPath, ha]
    simp [hpa, AsPath.length]

end FatTree.Plain.K40.Proof
