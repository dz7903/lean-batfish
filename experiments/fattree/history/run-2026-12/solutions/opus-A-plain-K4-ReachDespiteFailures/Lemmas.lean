import LeanBatfishLib

/-!
# Generic facts about a router's update used by the proof
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A router sends, over a session without add-path, the export of each best path it keeps
for sending: its own, or one active in its main RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hkeep with ⟨h1, h2⟩ | hact
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A route that no other routing route of its prefix beats is in the main RIB. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    exact hmin y hy hyn (by simpa using hynr)
  · exact Or.inl hyn

theorem setIfInBounds_has {acc : Array Route} {i : Nat} {r : Route} {net : Prefix}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network)
    (hy : ∃ y ∈ acc, y.network = net) : ∃ y ∈ acc.setIfInBounds i r, y.network = net := by
  obtain ⟨y, hy, hyn⟩ := hy
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, by rw [← hi hj, hyn]⟩
    exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hj, by simp⟩
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩, hyn⟩
    rw [Array.getElem_setIfInBounds_ne (by simpa using hj) hij]

theorem localBest_has {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (init : Array Route), (x ∈ l ∨ ∃ y ∈ init, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun (o : Route) => o.network == r.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) init,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro init h; simpa using h
  | cons a as ih =>
    intro init h
    simp only [List.foldl_cons]
    apply ih
    have key : (a = x ∨ ∃ y ∈ init, y.network = x.network) →
        ∃ y ∈ (let mech := (a.bgp.map BgpAttrs.originMechanism).getD .learned
          match init.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned == mech with
          | none => init.push a
          | some i => if localBest.less p (((a.bgp.map BgpAttrs.originMechanism).getD .learned)) a init[i]! then init.set! i a else init), y.network = x.network := by
      intro h'
      dsimp only
      split
      · rcases h' with rfl | ⟨y, hy, hyn⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
      · rename_i i hi
        have hiv := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hp, _⟩ := hiv
        have hnet : init[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
        have hex : ∃ y ∈ init, y.network = x.network := by
          rcases h' with rfl | h'
          · exact ⟨init[i], Array.getElem_mem hlt, hnet⟩
          · exact h'
        split
        · exact setIfInBounds_has (fun _ => hnet) hex
        · exact hex
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (key (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (key (Or.inr h))

/-- `step_main_block` without the condition on base routes: the main RIB is built from the
base routes, routes outside the block, and what the BGP RIB exposes. -/
theorem step_main' {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : N.blockRouterCheck block U menu r = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    ∃ others, Every (fun y => ¬ InBlock block y) others ∧
      st.main = mainRib (r.base ++ others ++ (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospfc⟩, hisisc⟩, _⟩ := hc
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, _, hstat', hgens, _, _, hmain⟩ :=
    step_parts h
  have ho := ospfStep_block hospfStep (every_outside_of_all hol) hospfc hold
    (fun l hl => ⟨_, hospf l hl⟩)
  have hi := isisStep_block hisisStep (every_outside_of_all hi1) (every_outside_of_all hi2)
    hisisc hold (fun l hl => ⟨_, hisis l hl⟩)
  have hstat'' : Every (fun y => ¬ InBlock block y) stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat' hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact every_outside_of_all hstat y (Array.mem_toList_iff.mp hx)
  have hgens' : Every (fun y => ¬ InBlock block y) gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      show ¬ block y.network = true
      rw [activate_network (mem_ret_toArray hzs hy)]
      simp only [Array.all_eq_true'] at hgen
      exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hgm))
  refine ⟨stat ++ gens ++ ospfRes.2.2.2.2 ++ isisRes.2.2, ?_, ?_⟩
  · have := ho.2.2.2.2
    have := hi.2.2
    every
  · rw [hmain]
    simp only [Array.append_assoc]
    rfl

end LeanBatfish.Model
