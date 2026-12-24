import experiments.fattree.runs.trial.Update
import experiments.fattree.runs.trial.Dom

/-!
# The CB-edges: a router selects a shortest route once a neighbor one step closer has
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The converged predicate "connected": the router's connected routes resolve its neighbors'
addresses, and `edge0_0` holds its connected route for the destination. -/
def Qc (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (v.val = 12 → ∃ c ∈ x.main, c.network = dst ∧ c.bgp = none ∧ c.generated = false ∧
    c.protocol = .connected)

/-- The converged predicate "selected": the router's routes for the destination in its main
RIB and best paths are the selected ones, and it has a best path it sends. -/
def Qs (v : Fin network.size) (x : RouterState) : Prop :=
  Every (FitsP block (SS (role v.val))) x.main ∧ Every (FitsP block (S (role v.val))) x.bgpBest ∧
  ∃ r ∈ x.bgpBest, r.network = dst ∧
    ((Rib.ofRoutes x.main).isActive r = true ∨ ∃ a, r.bgp = some a ∧ a.receivedFrom = .self)

theorem dom (a : Nat) (ha : 1 ≤ a) : Dominates (P a) (S a) := by
  match a, ha with
  | 1, _ => exact dom1
  | 2, _ => exact dom2
  | 3, _ => exact dom3
  | _ + 4, _ => exact dom4

theorem P_notLocal {a : Nat} (ha : 1 ≤ a) {c : Route} (hc : P a c) :
    (c.bgp.getD {}).isTrackableLocal = false := by
  have : Learned (match a with | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4)
      (match a with | 1 => reA0 | 2 => reC | 3 => reAp | _ => reEp) c := by
    match a, ha with
    | 1, _ => exact hc
    | 2, _ => exact hc
    | 3, _ => exact hc
    | _ + 4, _ => exact hc
  obtain ⟨b, hb, _, _, _, _, _, _, hm, _⟩ := this
  simp [hb, hm, BgpAttrs.isTrackableLocal]

/-- The update of a router whose candidates for the destination are in its interface and
include a selected one: it selects only selected routes, and one of them is active. -/
theorem select_of (v : Fin network.size) (hv : 1 ≤ role v.val) {st : RouterState} {p : BgpProcess}
    {main : Rib} {old cands : Array Route}
    (hmain : st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)))
    (hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) main old cands).2)
    (hC : ∀ c ∈ cands, c.network = dst → P (role v.val) c)
    (hS : ∃ s ∈ cands, s.network = dst ∧ S (role v.val) s) : Qs v st := by
  have hsel : ∀ y ∈ st.bgpBest, y.network = dst → S (role v.val) y := by
    rw [hbest]
    exact selectBgp_dominant_of hC (fun c hc => P_notLocal hv hc) hS (dom _ hv)
  have hv12 : v.val ≠ 12 := fun h => by rw [h] at hv; exact absurd hv (by decide)
  have hmm : ∀ y ∈ st.main, y.network = dst → y ∈ st.bgpBest := by
    intro y hy hn
    rcases main_mem v hmain hy hn with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hv12
    · exact h
  obtain ⟨s, hs, hsn, _⟩ := hS
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := main) (old := old) hs
  rw [← hbest] at hb
  have hbS := hsel b hb (hbn.trans hsn)
  have hbr : b.nonRouting = false := by
    have := P_of_S hbS
    match h : role v.val, hv with
    | 1, _ => rw [h] at this; exact this.choose_spec.2.2.2.1
    | 2, _ => rw [h] at this; exact this.choose_spec.2.2.2.1
    | 3, _ => rw [h] at this; exact this.choose_spec.2.2.2.1
    | _ + 4, _ => rw [h] at this; exact this.choose_spec.2.2.2.1
  have hb' : b ∈ network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting) :=
    Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbr]⟩)
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hb', rfl, hbr⟩
  have hy' : y ∈ st.main := hmain ▸ hy
  refine ⟨fun z hz hin => Or.inl (hsel z (hmm z hz (inBlock_iff.mp hin)) (inBlock_iff.mp hin)),
    fun z hz hin => hsel z hz (inBlock_iff.mp hin), y, hmm y hy' (hyn.trans (hbn.trans hsn)),
    hyn.trans (hbn.trans hsn), Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hy

/-- **A CB-edge**: once the neighbor `w` one step closer to the destination has selected, and
the router's connected routes resolve, the router's update selects. -/
theorem qs_edge (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hrole : role l.sender + 1 = role v.val) (hlt : l.sender < network.size)
    (Y : network.system.States) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hw : Qs ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩)) (hc : Qc v (Y v)) :
    Qs v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  obtain ⟨st, p, heq, hst, hp, hm, hagg, hmain, cands, hcands, hbest⟩ := upd v Y x hx
  rw [heq]
  have hv : 1 ≤ role v.val := by omega
  -- The candidates are in the interface, and those from `w` are selected routes.
  let Qv : Route → Prop := fun y =>
    P (role v.val) y ∧ ∀ a, y.bgp = some a → a.receivedFrom = .ip l.session.remoteIp → S (role v.val) y
  have hfits : Every (FitsP block Qv) cands := by
    refine bgpCandidates_fits (Q := Qv) (Pold := P (role v.val))
      (Pk := fun k => if k = l.sender then SS (role l.sender) else P (role k)) (M := fun _ _ => False)
      hcands (all_empty (Array.eq_empty_of_size_eq_zero (quiet_parts v).2.2.2.2.2.2.2.2.2.1))
      (all_empty hagg) ?_ ?_ ?_ ?_ ?_ ?_ (by simp [hx']) ?_ ?_
    · intro name mech _ pol _ y hy _ z hz
      rcases P_bgp hy with hb | ⟨h0, _⟩
      · rw [redistribute_bgpRoute hb] at hz; cases hz
      · omega
    · intro ip' s hmem
      have := Array.eq_empty_of_size_eq_zero (quiet_parts v).2.2.2.2.2.2.2.2.2.2.1
      rw [this] at hmem; simp at hmem
    · intro l' hl' k _
      exact (link_parts v l' (Array.mem_toList_iff.mpr hl')).2.2.1
    · intro l' hl' k _
      exact all_empty (Array.eq_empty_of_size_eq_zero
        (link_parts v l' (Array.mem_toList_iff.mpr hl')).2.2.2.1)
    · intro l' hl' k hk y hy hin
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte] at hy
        have hr' : role l'.sender + 1 = role v.val := by rw [hs]; exact hrole
        rw [← hs] at hy
        exact (send_S v hl' hk hr' y hy hin).mono fun z hz => ⟨P_of_S hz.1, fun _ _ _ => hz.1⟩
      · simp only [hs, ↓reduceIte] at hy
        refine (send_P v hl' hk y hy hin).mono fun z hz => ⟨hz.1, fun a ha hrf => ?_⟩
        obtain ⟨_, _, a', ha', hrf'⟩ := hz
        rw [ha] at ha'
        cases ha'
        rw [hrf] at hrf'
        have hipeq := ReceivedFrom.ip.inj hrf'
        exact absurd (link_ips v l' (Array.mem_toList_iff.mpr hl') l
          (Array.mem_toList_iff.mpr hl) hipeq.symm) hs
    · exact (Every.ofKeepsP (hY v).1).1
    · intro l' hl'
      have hlt' : l'.sender < network.size := by
        rw [size_eq]; exact (link_parts v l' (Array.mem_toList_iff.mpr hl')).1
      rw [states_lt Y hlt']
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte]
        exact hw.1
      · simp only [hs, ↓reduceIte]
        exact (Every.ofKeepsP (hY ⟨l'.sender, hlt'⟩).1).1
    · intro l' hl'
      have hlt' : l'.sender < network.size := by
        rw [size_eq]; exact (link_parts v l' (Array.mem_toList_iff.mpr hl')).1
      rw [states_lt Y hlt']
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte]
        exact fun z hz hin => Or.inl (hw.2.1 z hz hin)
      · simp only [hs, ↓reduceIte]
        exact (Every.ofKeepsP (hY ⟨l'.sender, hlt'⟩).1).2.2.1
  -- A selected route of `w` arrives.
  obtain ⟨r0, hr0, hr0n, hact⟩ := hw.2.2
  have hS0 : S (role l.sender) r0 := hw.2.1 r0 hr0 (inBlock_iff.mpr hr0n)
  have hk : network.routers[l.sender]? = some network.routers[l.sender] := getElem?_pos network.routers l.sender hlt
  obtain ⟨e, he, z, hz, hzS, hznh, a, hza, hzrf⟩ := deliver v hl hk hrole r0 hS0 hr0n
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pw, hpw, _, _⟩ := bgp_some ⟨l.sender, hlt⟩
  have hap := (link_parts v l (Array.mem_toList_iff.mpr hl)).2.2.1
  have hxs' := hxs
  rw [states_lt Y hlt] at hxs'
  have hexs : e ∈ xs := by
    rcases hact with hact | ⟨a0, ha0, hself⟩
    · exact exports_mem hxs' hpw hap hr0 hact he
    · exact exports_mem_self hxs' hpw hap hr0 (quiet_parts ⟨l.sender, hlt⟩).2.2.2.2.2.2.2.2.2.2.2 ha0
        hself he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    simp [resolvedIn, hznh, hc.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexs z hz hres
  have hzn : z.network = dst := by
    rw [(LeanBatfish.Reasoning.importRoute_network hz).1, (LeanBatfish.Reasoning.exportRoute_network he).1, hr0n]
  simp only [sourceKey, Prod.mk.injEq] at hyk
  obtain ⟨hyn, hyrf, _⟩ := hyk
  have hyQ := hfits y hy (inBlock_iff.mpr (hyn.trans hzn))
  rw [hza] at hyrf
  cases hyb : y.bgp with
  | none => rw [hyb] at hyrf; cases hyrf
  | some ay =>
    rw [hyb] at hyrf
    simp only [Option.map_some, Option.some.injEq] at hyrf
    have hyS := hyQ.2 ay hyb (by rw [hyrf, hzrf])
    refine select_of v hv hmain hbest (fun c hc hcn => (hfits c hc (inBlock_iff.mpr hcn)).1)
      ⟨y, hy, hyn.trans hzn, hyS⟩

end FatTree.Plain.K4.Trial
