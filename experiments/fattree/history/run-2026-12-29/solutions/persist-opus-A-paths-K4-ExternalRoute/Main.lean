import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Dyn

/-!
# Putting it together
-/

namespace FT

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Theory LeanBatfish.Reasoning

def J (p : Prefix) (t : Nat) (i : Fin N.size) (x : RouterState) : Prop := Inv p t i x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy; simp [RouterState.routes] at hy

theorem step_J {p : Prefix} {t : Nat} (hp : External p) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p t i x) (hY : ∀ k, J p t k (Y k)) : J p t i (N.system.update i Y x) := by
  refine ⟨step_safe hp i Y x hx (fun k => (hY k).1), ?_⟩
  rw [update_eq]
  unfold Router.update
  split
  · rename_i st hst
    have hrx := routerExtra_of i
    simp only [routerExtra, Bool.and_eq_true] at hrx
    have e : N.routers[i.val]! = N.routers[i] := by simp
    rw [e] at hrx
    refine step_fwd hst hrx.1.1.1 (fun k => ?_) (fun a ha => ?_)
    · by_cases hk : k < N.size
      · rw [states_eq Y k hk]; exact (hY _).2
      · have : N.states Y k = {} := by simp [Network.states, hk]
        rw [this]; exact allFwd_empty
    · obtain ⟨nw, ap, cs, med, org, hae⟩ := hx.1 a ha
      rw [hae]; rfl
  · rw [hold_eq]; exact (hY i).2

theorem res_update {p : Prefix} {t : Nat} (hp : External p) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p t i x) (hY : ∀ k, J p t k (Y k)) : Res i (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N stepCheck_true i Y x (announce_nh hx)
  have hJ := step_J hp i Y x hx hY
  rw [hupd] at hJ ⊢
  exact res_of_step hst hJ.2

theorem good_ofClass {p : Prefix} {t tier : Nat} {r : Route} (hg : GoodR p t tier r) : OfClass t r := by
  obtain ⟨_, _, _, _, _, _, _, fs, asns, hpath, _, hfs, hw⟩ := hg
  have hfab : ∀ f ∈ fs, f ∈ fabASes := fun f hf => ca_fab f (hfs f hf)
  intro u h1 h8
  unfold InClass
  rw [hpath, class_transfer (render_FW fs asns) (render_W asns) (AF_accepts hfab) (AW_accepts hw.1)
    (by intro c hc; rcases List.mem_append.mp hc with h | h
        · exact chars_alpha_F hfab c h
        · exact chars_alpha_W c h) h1 h8]
  exact hw.2 u h1 h8

theorem tier_of_edge {i : Fin N.size} (h : IsEdge N i) : tierOf i = 0 := by
  have := netSafe_true
  simp only [netSafe, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  have h2 := this.1.2 i.val (by have := N_size; have := i.isLt; omega)
  unfold IsEdge hostOf at h
  have e : N.routers[i.val]! = N.routers[i] := by simp
  rw [e] at h2
  rw [h2] at h
  simpa using h

theorem edge_index {i : Nat} (h : tierOf i = 0) : 12 ≤ i := by
  unfold tierOf at h; split at h
  · omega
  · split at h <;> omega


theorem J_init (p : Prefix) (t : Nat) (i : Fin N.size) : J p t i (N.init i) := by
  refine ⟨?_, allFwd_empty⟩
  intro r hr _
  simp [Network.init] at hr

/-- **The theorem.** -/
theorem main_thm (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    N.system.EventuallyStable (Announced N p t) N.init (External.Requirement N p t) := by
  intro ψ hf env henv
  have hJ : ∀ s i, J p t i (N.system.run ψ env N.init s i) :=
    N.system.run_invariant_adm (Announced N p t) (J p t) N.init (J_init p t)
      (fun i Y x hx hY => step_J hp i Y x hx hY) ψ env henv
  have hsucc : ∀ s i, ψ.active (s + 1) i = true →
      N.system.run ψ env N.init (s + 1) i = N.system.update i
        (fun k => N.system.run ψ env N.init (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
    intro s i ha
    have := run_succ N.system ψ env N.init s i
    rw [if_pos ha] at this
    exact this
  -- every router eventually resolves its neighbors
  have hRes : ∀ i, ∃ T, ∀ s, T ≤ s → Res i (N.system.run ψ env N.init s i) := by
    intro i
    refine ev_of_updates N.system hf env N.init i (Res i) 0 (fun s _ ha => ?_)
    rw [hsucc s i ha]
    exact res_update hp i _ _ (henv _ _) (fun k => hJ _ k)
  -- cores
  have hCore : ∀ i : Fin N.size, tierOf i = 2 → ∃ T, ∀ s, T ≤ s → HasR p (N.system.run ψ env N.init s i) := by
    intro i hi
    obtain ⟨TR, hTR⟩ := hRes i
    obtain ⟨T1, hT1⟩ := reads_after hf i i TR
    refine ev_of_updates N.system hf env N.init i (HasR p) T1 (fun s hs ha => ?_)
    rw [hsucc s i ha]
    exact live_core hp h1 h8 i hi _ _ (henv _ _) (hTR _ (hT1 (s + 1) (by omega)))
  -- links
  have hLink : ∀ (i : Fin N.size) (l : BgpLink), l ∈ N.routers[i].bgpLinks → liveLink t i l = true →
      isDown l.sender i = true → ∀ k : Fin N.size, k.val = l.sender →
      (∃ T, ∀ s, T ≤ s → HasR p (N.system.run ψ env N.init s k)) → ∃ T, ∀ s, T ≤ s → HasR p (N.system.run ψ env N.init s i) := by
    intro i l hl hlive hdn k hk ⟨Tk, hTk⟩
    obtain ⟨TR, hTR⟩ := hRes i
    obtain ⟨T1, hT1⟩ := reads_after hf i i TR
    obtain ⟨T2, hT2⟩ := reads_after hf i k Tk
    refine ev_of_updates N.system hf env N.init i (HasR p) (max T1 T2) (fun s hs ha => ?_)
    rw [hsucc s i ha]
    exact live_link i _ _ (henv _ _) hl hlive hdn (hTR _ (hT1 (s + 1) (by omega))) k hk
      (hTk _ (hT2 (s + 1) (by omega))) (hJ _ k).1
  -- edges
  have hlive := netLive_of h1 h8
  simp only [netLive, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hlive
  have hEdge : ∀ x < 8, ∃ T, ∀ s, T ≤ s → ∀ (hi : 12 + x < N.size), HasR p (N.system.run ψ env N.init s ⟨12 + x, hi⟩) := by
    intro x hx
    have hi : 12 + x < N.size := by rw [N_size]; omega
    have he := hlive.2 x hx
    simp only [edgeLive, Array.any_eq_true', Bool.and_eq_true] at he
    have e1 : N.routers[12 + x]! = N.routers[(⟨12 + x, hi⟩ : Fin N.size)] := by simp [hi]
    rw [e1] at he
    obtain ⟨la, hla, ⟨hdn1, hl1⟩, hrest⟩ := he
    have hlsa := linkSafe_parts (linkSafe_of hla)
    have ha20 : la.sender < N.size := by rw [N_size]; exact hlsa.1
    have e2 : N.routers[la.sender]! = N.routers[(⟨la.sender, ha20⟩ : Fin N.size)] := by simp [ha20]
    rw [e2] at hrest
    obtain ⟨lc, hlc, hdn2, hl2⟩ := hrest
    have hlsc := linkSafe_parts (linkSafe_of hlc)
    have hc20 : lc.sender < N.size := by rw [N_size]; exact hlsc.1
    have htc : tierOf lc.sender = 2 := by
      have t1 : tierOf la.sender = tierOf (12 + x) + 1 := by simpa [isDown] using hdn1
      have t2 : tierOf lc.sender = tierOf la.sender + 1 := by simpa [isDown] using hdn2
      have t0 : tierOf (12 + x) = 0 := by unfold tierOf; split <;> (try split) <;> omega
      omega
    have hc := hCore ⟨lc.sender, hc20⟩ htc
    have ha := hLink ⟨la.sender, ha20⟩ lc hlc hl2 hdn2 ⟨lc.sender, hc20⟩ rfl hc
    obtain ⟨T, hT⟩ := hLink ⟨12 + x, hi⟩ la hla hl1 hdn1 ⟨la.sender, ha20⟩ rfl ha
    exact ⟨T, fun s hs _ => hT s hs⟩
  obtain ⟨T, hT⟩ := exists_bound (fun x s => ∀ (hi : 12 + x < N.size), HasR p (N.system.run ψ env N.init s ⟨12 + x, hi⟩)) 8 hEdge
  refine ⟨T, fun s hs => ⟨?_, ?_⟩⟩
  · intro i hi
    have h0 := tier_of_edge hi
    have h12 := edge_index h0
    have hlt : i.val < 20 := by have := N_size; have := i.isLt; omega
    have := hT (i.val - 12) (by omega) s hs (by rw [show 12 + (i.val - 12) = i.val by omega]; exact i.isLt)
    obtain ⟨r, hr, hrn⟩ := this
    have e : (⟨12 + (i.val - 12), by rw [show 12 + (i.val - 12) = i.val by omega]; exact i.isLt⟩ : Fin N.size) = i := by
      ext; simp; omega
    rw [e] at hr
    exact ⟨r, hr, hrn⟩
  · intro i r ⟨hr, hrn⟩
    have hg := (hJ s i).1 r (Or.inr (Or.inr hr)) hrn
    exact ⟨by rw [communitiesOf_eq]; exact hg.2.2.2.1, good_ofClass hg⟩

end FT
