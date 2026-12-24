import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Ev
import experiments.fattree.runs.trial.Helpers

/-! The liveness argument for the fat tree with 4 pods under `guarded`. -/

namespace FatTree.Guarded.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning LeanBatfish.Policy
open FatTree

/-! ## The computed checks -/

theorem allCheck_ok : allCheck = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by
  have := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at this
  exact this.1.1.1.1

theorem blockCheck_ok (i : Fin network.size) :
    network.blockRouterCheck blk U menu network.routers[i] = true := by
  have := allCheck_ok
  simp only [allCheck, Bool.and_eq_true, Array.all_eq_true'] at this
  exact this.1.1.1.2 _ (Array.getElem_mem _)

theorem fwdCheck_ok (i : Fin network.size) : fwdRouterB network.routers[i] = true := by
  have := allCheck_ok
  simp only [allCheck, Bool.and_eq_true, Array.all_eq_true'] at this
  exact this.1.1.2 _ (Array.getElem_mem _)

theorem getD_fin (i : Fin network.size) :
    network.routers.getD i.val default = network.routers[i] := by
  simp [Array.getD_eq_getD_getElem?]

theorem routerCheck_ok (i : Fin network.size) : routerCheck i.val network.routers[i] = true := by
  have := allCheck_ok
  simp only [allCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  have := this.1.2 i.val i.isLt
  rwa [getD_fin] at this

theorem size_eq : network.size = 20 := by native_decide

def originFin : Fin network.size := ⟨origin, by rw [size_eq]; decide⟩

theorem originCheck_ok : originB origin network.routers[originFin] = true := by
  have := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at this
  have h := this.2
  rwa [show origin = originFin.val from rfl, getD_fin] at h

theorem finalCheck_ok : finalCheck = true := by native_decide

/-- What `routerCheck` says. -/
structure RouterFacts (i : Fin network.size) : Prop where
  index : network.routers[i].index = i.val
  ann : network.routers[i].announcements = #[]
  bgp : ∃ p, network.routers[i].bgp = some p ∧ p.aggregates = #[] ∧
    (Bgp.ribSettings p).multipath = false
  key : keyCheck i.val network.routers[i] = true
  links : ∀ l ∈ network.routers[i].bgpLinks, l.sender ≠ i.val ∧ l.sender < network.size

theorem routerFacts (i : Fin network.size) : RouterFacts i := by
  have h := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Array.all_eq_true',
    bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hidx, hann⟩, hagg⟩, hmp⟩, hkey⟩, hl⟩ := h
  refine ⟨hidx, hann, ?_, hkey, hl⟩
  cases hp : network.routers[i].bgp with
  | none => rw [hp] at hagg; cases hagg
  | some p =>
    rw [hp] at hagg hmp
    simp only [Option.map_some, Option.some.injEq, Array.isEmpty_iff, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hagg hmp
    exact ⟨p, rfl, by simpa using hagg, hmp⟩


/-! ## The invariant -/

/-- What every router holds at every time: its routes for the destination are among `U`, and
all its routes are usable for forwarding. -/
def Inv (k : Nat) (x : RouterState) : Prop := KeepsBlock blk (U k) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem inv_empty (k : Nat) : Inv k {} := ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_fin (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  unfold Network.states
  rw [dif_pos i.isLt]

theorem inv_states {Y : Fin network.size → RouterState} (hY : ∀ k : Fin network.size, Inv k (Y k))
    (k : Nat) : Inv k (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · rw [dif_pos h]; exact hY _
  · rw [dif_neg h]; exact inv_empty k

theorem update_eq (i : Fin network.size) (Y : network.system.States) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

theorem inv_step {i : Fin network.size} {Y : network.system.States}
    (hY : ∀ k : Fin network.size, Inv k (Y k)) {st : RouterState}
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    Inv i st := by
  have hidx := (routerFacts i).index
  refine ⟨?_, ?_⟩
  · have := step_block h (blockCheck_ok i) (menu := menu)
      (by rw [hidx]; exact (inv_states hY _).1) (by simp)
      (fun l _ => (inv_states hY _).1) (fun l _ => (inv_states hY _).1)
      (fun l _ => (inv_states hY _).1)
    rwa [hidx] at this
  · exact step_fwd h (fwdCheck_ok i) (fun k => (inv_states hY k).2) (by simp)

theorem inv_run (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t (k : Fin network.size), Inv k (network.system.run ψ env network.init t k) := by
  refine network.system.run_invariant_adm (Quiet network) (fun k x => Inv k x) network.init
    (fun k => inv_empty k) ?_ ψ env henv
  intro i Y x hx hY
  simp only [Quiet] at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  exact inv_step hY hst


/-! ## After an update -/

/-- What holds of router `i` once it has updated: its main RIB holds its base routes, and its
best paths for the destination are BGP routes it keeps for export. -/
def Upd (i : Fin network.size) (x : RouterState) : Prop :=
  (∃ rs, x.main = mainRib rs ∧ ∀ c ∈ network.routers[i].base, c ∈ rs) ∧
  ∀ r ∈ x.bgpBest, r.network = dst → keepB network.routers[i] x r = true ∧ IsBgpProto r

/-- The router selects a route for the destination. -/
def Has (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = dst

theorem blk_iff {n : Prefix} : blk n = true ↔ n = dst := by
  simp [blk]

theorem mem_U_of_best {k : Nat} {x : RouterState} (h : Inv k x) {r : Route}
    (hr : r ∈ x.bgpBest) (hn : r.network = dst) : r ∈ U k :=
  h.1.1 r (Array.mem_append_right _ hr) (blk_iff.mpr hn)

theorem mem_U_of_main {k : Nat} {x : RouterState} (h : Inv k x) {r : Route}
    (hr : r ∈ x.main) (hn : r.network = dst) : r ∈ U k :=
  h.1.1 r (Array.mem_append_left _ (Array.mem_append_left _ hr)) (blk_iff.mpr hn)

/-- The BGP RIB of a step, as a selection among candidates. -/
theorem step_bgp {i : Fin network.size} {X : Nat → RouterState} {st : RouterState}
    (h : network.routers[i].step network.routers X #[] = .ok st) :
    ∃ p cands, network.routers[i].bgp = some p ∧
      network.routers[i].bgpCandidates network.routers p X (X network.routers[i].index)
        (Rib.ofRoutes (X network.routers[i].index).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (X network.routers[i].index).main) (X network.routers[i].index).bgp cands := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨p, hp, _⟩ := (routerFacts i).bgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hc, heq⟩

theorem upd_step {i : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ k : Fin network.size, Inv k (Y k)) {st : RouterState}
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) : Upd i st := by
  have hinv := inv_step hY h
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  obtain ⟨p, cands, hp, hc, heq⟩ := step_bgp h
  obtain ⟨p', hp', hagg, hmp⟩ := (routerFacts i).bgp
  rw [hp] at hp'; cases hp'
  refine ⟨⟨_, hmain, fun c hc => ?_⟩, fun r hr hn => ⟨?_, ?_⟩⟩
  · simp only [Array.mem_append]; left; left; left; left; left; exact hc
  · have hrU := mem_U_of_best hinv hr hn
    have hkey := (routerFacts i).key
    simp only [keyCheck, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hkey
    rcases hkey r hrU with hb | hk
    · rw [blk_iff.mpr hn] at hb; cases hb
    · unfold keepB
      cases hnr : r.nonRouting
      · rw [hnr] at hk
        simp only [Bool.false_eq_true, if_false, Array.all_eq_true', Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hk
        have hmem : r ∈ st.main := by
          rw [hmain]
          refine mem_mainRib_of_key ?_ hnr ?_
          · simp only [Array.mem_append, hp]
            right
            refine Array.mem_filter.mpr ⟨?_, by simp [hnr]⟩
            simp only [exposed, hmp, Bool.not_false, if_true]
            exact hr
          · intro y hy hyn
            have hyU := mem_U_of_main hinv (hmain ▸ hy) (hyn.trans hn)
            rcases hk y hyU with (h1 | h1) | h1
            · rw [blk_iff.mpr (hyn.trans hn)] at h1; cases h1
            · rw [nonRouting_of_mainRib hy] at h1; cases h1
            · exact h1
        rw [Bool.or_eq_true]; right
        rw [hmain] at hmem ⊢
        exact isActive_mainRib hmem
      · rw [hnr] at hk
        simp only [if_true] at hk
        rw [Bool.or_eq_true]; left; exact hk
  · exact bgpCandidates_protocol hc (routerFacts i).ann hagg r
      (mem_selectBgp (Or.inr (by rw [← heq]; exact hr)))


theorem resolved_of {i : Fin network.size} {x : RouterState} (hu : Upd i x) (hf : AllFwd x)
    {z : Route} (hz : resolvesB network.routers[i] z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvedIn
  unfold resolvesB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true, beq_iff_eq] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      obtain ⟨c, hc, hcb⟩ := Array.any_eq_true'.mp hz
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcb
      obtain ⟨hnr, hnet⟩ := hcb
      obtain ⟨⟨rs, hmain, hbase⟩, _⟩ := hu
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨c, hbase c hc, rfl, hnr⟩
      have hyf : y.nonForwarding = false := hf y (by
        unfold RouterState.routes
        simp only [Array.mem_append]
        left; left; left; left; left; left; left; left
        rw [hmain]; exact hy)
      rw [hmain]
      exact resolvable_mainRib hy hyf c.network.len.isLt (by rw [hyn]; exact hnet)
  · rfl


theorem states_index (i : Fin network.size) (Y : Fin network.size → RouterState) :
    network.states Y network.routers[i].index = Y i := by
  rw [(routerFacts i).index, states_fin]

/-- **One link**: a router selects a route for the destination after an update in which it
reads, over a link that passes `linkOkB`, a neighbor that selects one. -/
theorem has_link {i : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ k : Fin network.size, Inv k (Y k)) (hUi : Upd i (Y i))
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hok : linkOkB network.routers[i] l = true)
    {k : Fin network.size} (hk : l.sender = k.val) (hHas : Has (Y k)) (hUk : Upd k (Y k))
    {st : RouterState} (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    Has st := by
  obtain ⟨p, cands, hp, hc, heq⟩ := step_bgp h
  rw [states_index] at hc heq
  unfold linkOkB at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hap, hok⟩ := hok
  have hk' : network.routers[l.sender]? = some network.routers[k] := by
    rw [hk]; simp
  rw [hk'] at hok
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hok
  obtain ⟨_, hall⟩ := hok
  obtain ⟨r, hr, hrn⟩ := hHas
  obtain ⟨hkeep, hproto⟩ := hUk.2 r hr hrn
  have hrU : r ∈ U l.sender := hk ▸ mem_U_of_best (hY k) hr hrn
  have hr' := hall r hrU
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hr'
  rcases hr' with (h1 | h1) | h1
  · rw [blk_iff.mpr hrn] at h1; cases h1
  · rcases hproto with hp' | hp' <;> simp [hp'] at h1
  · split at h1
    · rename_i e he
      split at h1
      · rename_i z hz
        simp only [Bool.and_eq_true] at h1
        obtain ⟨hzb, hres⟩ := h1
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk'
        rw [hk, states_fin] at hxs
        obtain ⟨pk, hpk, _⟩ := (routerFacts k).bgp
        have he' := exports_mem' hxs hpk (by simpa using hap) hr hkeep he
        have hres' := resolved_of hUi (hY i).2 hres
        obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk' xs
          (by rw [hk, states_fin]; exact hxs) e he' z hz hres'
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
        refine ⟨b, by have hh := congrArg Prod.snd heq; simp only at hh; rw [hh]; exact hb, ?_⟩
        rw [hbn, show y.network = z.network from congrArg (·.1) hyk]
        exact blk_iff.mp hzb
      · cases h1
    · cases h1

/-- **Origination**: the router `edge0_0` selects a route for the destination after any update
that follows another. -/
theorem has_origin {Y : Fin network.size → RouterState}
    (hY : ∀ k : Fin network.size, Inv k (Y k)) (hU : Upd originFin (Y originFin))
    {st : RouterState}
    (h : network.routers[originFin].step network.routers (network.states Y) #[] = .ok st) :
    Has st := by
  obtain ⟨p, cands, hp, hc, heq⟩ := step_bgp h
  rw [states_index] at hc heq
  have ho := originCheck_ok
  unfold originB at ho
  rw [hp] at ho
  simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true'] at ho
  obtain ⟨⟨c, hc0, hcb⟩, hall⟩ := ho
  obtain ⟨⟨rs, hmain, hbase⟩, _⟩ := hU
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨c, hbase c hc0, rfl, hcb.2⟩
  have hyd : y.network = dst := hyn.trans (blk_iff.mp hcb.1)
  have hym : y ∈ (Y originFin).main := by rw [hmain]; exact hy
  have hyU := mem_U_of_main (hY originFin) hym hyd
  rcases hall y hyU with (h1 | h1) | h1
  · rw [blk_iff.mpr hyd] at h1; cases h1
  · rw [nonRouting_of_mainRib hy] at h1; cases h1
  · obtain ⟨⟨name, mech⟩, hm, h2⟩ := List.any_eq_true.mp h1
    split at h2
    · rename_i pol hpol
      split at h2
      · rename_i o ho
        obtain ⟨y', hy', hyo⟩ := bgpCandidates_orig hc (by simpa [bgpOrigination] using hm) hpol
          hym ho
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y originFin).main) (old := (Y originFin).bgp) hy'
        refine ⟨b, by have hh := congrArg Prod.snd heq; simp only at hh; rw [hh]; exact hb, ?_⟩
        rw [hbn, hyo]
        exact blk_iff.mp h2
      · cases h2
    · cases h2


/-! ## Runs -/

theorem good_zero {F : Option (Nat × Nat)} {i : Fin network.size} (h : good F 0 i = true) :
    i = originFin := by
  simp only [good, goodArr, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simp only [Option.map_some, Option.getD_some, beq_iff_eq] at h
  exact Fin.ext h

theorem good_succ {F : Option (Nat × Nat)} {n : Nat} {i : Fin network.size}
    (h : good F (n + 1) i = true) :
    good F n i = true ∨ ∃ l ∈ network.routers[i].bgpLinks, good F n l.sender = true ∧
      failedB F l.sender i = false ∧ linkOkB network.routers[i] l = true := by
  simp only [good, goodArr, goodStep, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, Array.any_eq_true',
    Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨l, hl, ⟨hg, hf⟩, hok⟩
  · left; simpa [good, Array.getD_eq_getD_getElem?] using h
  · right; exact ⟨l, hl, by simpa [good, Array.getD_eq_getD_getElem?] using hg, hf, hok⟩

section
variable (ψ : Schedule network.size) (env : network.system.Env)

theorem upd_ev (hlive : ∀ i, ψ.Live i) (henv : ∀ t i, Quiet network i (env t i))
    (i : Fin network.size) :
    ∃ T, ∀ t, T ≤ t → Upd i (network.system.run ψ env network.init t i) := by
  refine ev_update network.system i (hlive i) [] (by simp) (fun _ _ => True) (by simp)
    (fun k x => Inv k x) (inv_run ψ env henv) (Upd i) ?_
  intro t Y hY _
  rw [show env t i = #[] from henv t i]
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  exact upd_step hY hst

theorem ev_and {P Q : Nat → Prop} (hP : ∃ T, ∀ t, T ≤ t → P t) (hQ : ∃ T, ∀ t, T ≤ t → Q t) :
    ∃ T, ∀ t, T ≤ t → P t ∧ Q t := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

theorem live (F : Option (Nat × Nat)) (hself : ∀ u, failedB F u u = false)
    (hlive : ∀ i, ψ.Live i)
    (hfresh : ∀ u v : Fin network.size, failedB F u.val v.val = false → ψ.Fresh v u)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ n (i : Fin network.size), good F n i = true →
      ∃ T, ∀ t, T ≤ t → Has (network.system.run ψ env network.init t i) ∧
        Upd i (network.system.run ψ env network.init t i) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi := good_zero hi
    subst hi
    refine ev_update network.system originFin (hlive _) [originFin]
      (fun k hk => by simp at hk; subst hk; exact hfresh _ _ (hself _))
      (fun k x => Upd k x) (fun k hk => by simp at hk; subst hk; exact upd_ev ψ env hlive henv _)
      (fun k x => Inv k x) (inv_run ψ env henv) (fun x => Has x ∧ Upd originFin x) ?_
    intro t Y hY hQ
    rw [show env t originFin = #[] from henv t originFin]
    obtain ⟨st, hst, heq⟩ := update_eq originFin Y
    rw [heq]
    exact ⟨has_origin hY (hQ originFin (by simp)) hst, upd_step hY hst⟩
  | succ n ih =>
    intro i hi
    rcases good_succ hi with hg | ⟨l, hl, hg, hf, hok⟩
    · exact ih i hg
    obtain ⟨hne, hlt⟩ := (routerFacts i).links l hl
    let k : Fin network.size := ⟨l.sender, hlt⟩
    have hki : k ≠ i := fun h => hne (congrArg Fin.val h)
    refine ev_update network.system i (hlive _) [k, i] ?_
      (fun j x => Upd j x ∧ (j = k → Has x)) ?_ (fun k x => Inv k x) (inv_run ψ env henv)
      (fun x => Has x ∧ Upd i x) ?_
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hfresh _ _ hf
      · exact hfresh _ _ (hself _)
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · obtain ⟨T, hT⟩ := ih k hg
        exact ⟨T, fun t ht => ⟨(hT t ht).2, fun _ => (hT t ht).1⟩⟩
      · obtain ⟨T, hT⟩ := upd_ev ψ env hlive henv j
        exact ⟨T, fun t ht => ⟨hT t ht, fun h => absurd h.symm hki⟩⟩
    · intro t Y hY hQ
      rw [show env t i = #[] from henv t i]
      obtain ⟨st, hst, heq⟩ := update_eq i Y
      rw [heq]
      have hQk := hQ k (by simp)
      exact ⟨has_link hY (hQ i (by simp)).1 hl hok rfl (hQk.2 rfl) hQk.1 hst, upd_step hY hst⟩

end

theorem ev_all {n : Nat} (R : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → R i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, R i t := by
  suffices ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, R i t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩
  intro l
  induction l with
  | nil => exact ⟨0, fun _ _ i hi => by cases hi⟩
  | cons a l ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h a
    refine ⟨max T1 T2, fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 t (by omega)
    · exact h1 t (by omega) i hi

end FatTree.Guarded.K4.Sol
