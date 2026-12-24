import experiments.fattree.runs.trial.Generic

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

section
variable {N : Network} {U Rr : Nat → Array Route} {e00 : Fin N.size}
  {E : List (IndexedCBGraph.Edge N.size Bool)}

theorem states_eq (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  by_cases h : k < N.size
  · rw [states_eq Y h]; exact ⟨(hY _).1, (hY _).2.1⟩
  · simp only [Network.states, h, dite_false]
    refine ⟨keepsBlock_empty, ?_⟩
    simp [AllFwd, RouterState.routes, Every]

theorem update_step (H : Hyps N U Rr e00 E) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N H.step v Y x (by rw [hx]; simp)

theorem old_eq (H : Hyps N U Rr e00 E) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    N.states Y N.routers[v].index = Y v := by
  rw [H.idx v, states_eq Y v.isLt]

theorem inv_step (H : Hyps N U Rr e00 E) {v : Fin N.size} {Y : Fin N.size → RouterState}
    {x : Input} (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) : Inv N U v st := by
  refine ⟨?_, ?_, ?_⟩
  · have := step_block (menu := menu) h (H.block v) (by rw [old_eq H v Y, H.idx v]; exact (hY v).1)
      (by rw [hx]; simp) (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [H.idx v] at this
  · exact step_fwd h (H.fwd v) (fun k => (states_inv hY k).2) (by rw [hx]; simp)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
    exact ⟨_, hmain⟩

theorem main_base {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ N.routers[v].base, c ∈ rs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  exact ⟨_, hmain, fun c hc => by
    simp only [Array.mem_append]; left; left; left; left; left; exact hc⟩

theorem qf_step (H : Hyps N U Rr e00 E) {v : Fin N.size} {Y : Fin N.size → RouterState}
    {x : Input} (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) : QF N Rr v st := by
  have hinv := inv_step H hx hY h
  obtain ⟨rs, hmain, hbase⟩ := main_base h
  refine ⟨fun z hz => ?_, fun c hc hcd => ?_⟩
  · unfold resolvedIn
    split
    · rename_i nh hnh
      obtain ⟨len, c, hc, hnr, hnet⟩ := H.conn v z hz nh hnh
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network) ⟨c, hbase c hc, rfl, hnr⟩
      have hfwd : y.nonForwarding = false := (AllFwd.tables hinv.2.1).1 y (hmain ▸ hy)
      have := resolvable_mainRib hy hfwd len.isLt (ip := nh) (by rw [hyn, hnet])
      rw [hmain, this]; try simp
    · rfl
  · obtain ⟨_, hnr, ha, hm⟩ := H.base v c hc hcd
    rw [hmain]
    exact mem_mainRib_zero (hbase c hc) hnr ha hm

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepB k.config ks r = true) {e : Route}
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
    · simp only [keepB, Bool.or_eq_true, Bool.and_eq_true] at hkeep
      rcases hkeep with hk | hk
      · simp [hk, he, bind, Except.bind, pure, Except.pure]
      · simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


end

end FatTree.Irregular.K12.Sol
