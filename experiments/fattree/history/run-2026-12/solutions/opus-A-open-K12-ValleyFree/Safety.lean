import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Reject

/-!
# Safety: every router holds only routes of `U` for the destination, at every time
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem wan_none {c : Configuration} {s : Bgp.Session} {x z : Route}
    (hw : wanSessionB c s = true) (hx : blk x.network = true) :
    Bgp.importRoute c s x ≠ .ok (some z) := by
  intro h
  have hxd : x.network = FatTree.dst := by simpa [blk] using hx
  unfold wanSessionB at hw
  split at hw
  · rename_i pol hpol
    split at hw
    · rename_i name ts fs rest hs
      simp only [Bool.and_eq_true] at hw
      obtain ⟨hts, hl⟩ := hw
      split at hl
      · rename_i l hfind
        have hts' : ts = #[.traceable #[.static .returnFalse]] := by
          unfold isReturnFalse at hts
          split at hts
          · rename_i inner hinner
            split at hts
            · rename_i t ht
              have : t = .returnFalse := by simpa using hts
              subst this
              apply Array.ext'
              rw [hinner]
              simp only [List.cons.injEq, Statement.traceable.injEq, and_true]
              apply Array.ext'
              simpa using ht
            · cases hts
          · cases hts
        subst hts'
        unfold Bgp.importRoute at h
        cases hb : x.bgp with
        | none => simp [hb, pure, Except.pure] at h
        | some attrs =>
          by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
          · simp [hb, hc, pure, Except.pure, bind, Except.bind] at h
          · cases hn : x.nextHopIp? with
            | none => simp [hb, hc, hn, pure, Except.pure, bind, Except.bind, throw, throwThe,
                MonadExceptOf.throw] at h
            | some nh =>
              simp only [hb, hc, hn, hpol, pure, Except.pure, bind, Except.bind, Bool.false_eq_true,
                ↓reduceIte] at h
              split at h
              · cases h
              · rename_i o ho
                have hacc := process_rejects (ctx := Bgp.policyContext c s .in x) hs hfind
                  (by show l.permits x.network = true; rw [hxd]; exact hl) o ho
                simp [hacc] at h
      · cases hl
    · cases hw
  · cases hw


section
variable {M : Network} {T : Array (Array Route)} {R : Array Nat} (hall : allB M T R = true)
  (hstep : M.stepCheck = true)

include hall in
/-- The block check holds with any menu whose routes the WAN sessions refuse. -/
theorem blockCheck_menu {r : Router} (hr : r ∈ M.routers) (menu : Nat → Ip → Array Route) :
    M.blockRouterCheck blk (U T) menu r = true := by
  have h0 : M.blockRouterCheck blk (U T) (fun _ _ => #[]) r = true := by
    have := blockB_of hall
    simp only [blockB, Array.all_eq_true'] at this
    exact this r hr
  have hw : ∀ e ∈ r.externalPeers, wanSessionB r.config e.2 = true := by
    have := wanB_of hall
    simp only [wanB, Array.all_eq_true'] at this
    exact this r hr
  have hext : r.externalPeers.all (fun (ip, s) =>
      (menu r.index ip).all fun x => fitsOpt blk (U T r.index) (Bgp.importRoute r.config s x)) = true := by
    simp only [Array.all_eq_true'] at hw ⊢
    intro e he x _
    have hws := hw e he
    unfold fitsOpt
    split
    · rename_i y hy
      unfold fitsB
      by_cases hb : blk y.network = true
      · exfalso
        have hxn := (importRoute_network hy).1
        exact wan_none hws (by rw [← hxn]; exact hb) hy
      · simp [hb]
    · rfl
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true] at h0 ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h0.1.1.1.1.1.1.1.1, h0.1.1.1.1.1.1.1.2⟩, h0.1.1.1.1.1.1.2⟩, h0.1.1.1.1.1.2⟩,
    h0.1.1.1.1.2⟩, h0.1.1.1.2⟩, h0.1.1.2⟩, h0.1.2⟩,
    ⟨⟨⟨h0.2.1.1.1, h0.2.1.1.2⟩, hext⟩, h0.2.2⟩⟩

theorem states_keeps (Y : Fin M.size → RouterState) (hY : ∀ k : Fin M.size, KeepsBlock blk (U T k) (Y k)) :
    ∀ s, KeepsBlock blk (U T s) (M.states Y s) := by
  intro s
  unfold Network.states
  by_cases h : s < M.size
  · simp only [h, dite_true]; exact hY _
  · simp only [h, dite_false]; exact keepsBlock_empty

theorem open_nextHop {i : Fin M.size} {x : Input} (hx : FatTree.Open M i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, path, comms, med, orig, h⟩ := hx a ha
  rw [h]
  rfl

theorem routers_mem (i : Fin M.size) :
    @Membership.mem Router (Array Router) _ M.routers (M.routers[i]) := Array.getElem_mem i.2

include hall hstep in
/-- An update keeps the block in `U`, whatever the WAN announces. -/
theorem update_keeps (i : Fin M.size) (Y : M.system.States) (x : Input) (hx : FatTree.Open M i x)
    (hY : ∀ k : Fin M.size, KeepsBlock blk (U T k) (Y k)) : KeepsBlock blk (U T i) (M.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok M hstep i Y x (open_nextHop hx)
  rw [heq]
  have hidx : (M.routers[i]).index = i.val := by
    have := indexB_of hall
    simp only [indexB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
    have := (this i.val i.isLt).1
    simpa [Array.getD, i.isLt] using this
  have hk := states_keeps Y hY
  have := step_block (menu := fun _ _ => x.map (·.2)) hst (blockCheck_menu hall (routers_mem i) _)
    (hk _) (fun a ha _ => Array.mem_map_of_mem ha) (fun l _ => hk _) (fun l _ => hk _)
    (fun l _ => hk _)
  rw [hidx] at this
  exact this

include hall hstep in
/-- At every time, every router keeps the block in `U`. -/
theorem always_keeps (ψ : Theory.Schedule M.size) (env : M.system.Env)
    (henv : ∀ t i, FatTree.Open M i (env t i)) :
    ∀ t (i : Fin M.size), KeepsBlock blk (U T i) (M.system.run ψ env M.init t i) :=
  M.system.run_invariant_adm (FatTree.Open M) (fun i x => KeepsBlock blk (U T i) x) M.init
    (fun _ => keepsBlock_empty) (fun i Y x hx hY => update_keeps hall hstep i Y x hx hY) ψ env henv

end

end FatTree.Trial
