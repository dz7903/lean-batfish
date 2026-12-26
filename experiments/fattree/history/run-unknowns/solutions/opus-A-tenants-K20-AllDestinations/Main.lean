import experiments.fattree.runs.trial.Steps
import experiments.fattree.runs.trial.Liveness
import experiments.fattree.spec.Properties.Reach

/-!
# Every edge router eventually selects a route for the destination

For any network that passes `netCheck` and, for a destination `d`, route lists `U` and a tree
`T` that pass `destCheckWith`, the requirement `Reach.Requirement N d` is eventually stable.

* The invariant (`Inv`): each router's routes for `d` are among its list, and its routing best
  paths have distance at least 1 (so they are not its base routes).
* Each router's main RIB holds its base routes after its first update (`G0`).
* By induction on the rank in the tree: the origin selects the route it originates, and every
  other router selects a route once its parent does (`Gd`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy Reasoning

def Uf (U : Array (Array Route)) (k : Nat) : Array Route := U.getD k #[]

/-- The routing best paths have distance at least 1. -/
def AdminOk (x : RouterState) : Prop := ∀ r ∈ x.bgpBest, r.nonRouting = false → 1 ≤ r.admin

def Inv (U : Array (Array Route)) (d : Prefix) (k : Nat) (x : RouterState) : Prop :=
  KeepsBlock (blockOf d) (Uf U k) x ∧ AdminOk x

def G0 (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib (N.routers[i].base ++ rs)

def Gd (d : Prefix) (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = d

theorem getD_fin {α : Type} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size) :
    a.getD i default = a[i] := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem net_facts {N : Network} (h : netCheck N = true) :
    N.stepCheckX = true ∧ ∀ i : Fin N.size, N.routers[i].index = i ∧
      N.routers[i].bgp.isSome = true ∧ routerAdminOk N.routers[i] = true := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i => ?_⟩
  have := h.2 i i.isLt
  rw [getD_fin N.routers i i.isLt] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem states_fin (N : Network) (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i = Y i := by
  simp [Network.states]

theorem states_ge (N : Network) (Y : Fin N.size → RouterState) (k : Nat) (h : ¬ k < N.size) :
    N.states Y k = {} := by
  simp [Network.states, h]

theorem states_fin' (N : Network) (Y : N.system.States) (i : Fin N.size) :
    N.states Y i = Y i := by
  simp [Network.states] <;> rfl

theorem states_lt' (N : Network) (Y : N.system.States) (k : Nat) (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h] <;> rfl

theorem states_lt (N : Network) (Y : Fin N.size → RouterState) (k : Nat) (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

section

variable {N : Network} {d : Prefix} {U : Array (Array Route)}

/-! ## The invariant -/

theorem inv_update (hnet : netCheck N = true)
    (hblock : N.routers.all (N.blockRouterCheck (blockOf d) (Uf U) noMenu) = true)
    (i : Fin N.size) (Y : N.system.States) (x : Input) (hx : Quiet N i x)
    (hY : ∀ k : Fin N.size, Inv U d k (Y k)) : Inv U d i (N.system.update i Y x) := by
  obtain ⟨hstep, hfacts⟩ := net_facts hnet
  obtain ⟨hidx, hbgp, hadm⟩ := hfacts i
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, hupd⟩ := update_okX N hstep i Y #[] (by simp)
  rw [hupd]
  have hkeep : ∀ k : Nat, KeepsBlock (blockOf d) (Uf U k) (N.states Y k) := by
    intro k
    by_cases hk : k < N.size
    · rw [states_lt N Y k hk]; exact (hY _).1
    · rw [states_ge N Y k hk]; exact keepsBlock_empty
  have hc : N.blockRouterCheck (blockOf d) (Uf U) noMenu N.routers[i] = true := by
    simp only [Array.all_eq_true'] at hblock
    exact hblock _ (Array.getElem_mem _)
  refine ⟨?_, ?_⟩
  · have := step_block hst hc (hkeep _) (by simp) (fun l _ => hkeep _) (fun l _ => hkeep _)
      (fun l _ => hkeep _)
    rwa [hidx] at this
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hbgp
    obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
    obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgpStep
    have heq2 := congrArg Prod.snd heq
    simp only [] at heq2
    unfold routerAdminOk at hadm
    simp only [hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
      decide_eq_true_eq] at hadm
    obtain ⟨⟨⟨⟨hka, hann⟩, hext⟩, hagg⟩, hlink⟩ := hadm
    intro r hr hnr
    rw [heq2] at hr
    exact bgpCandidates_admin hcands hka hann hagg (m := 1)
      (by have hext' : N.routers[(i : Nat)].externalPeers = #[] := hext; simp [hext']) hlink r
      (mem_selectBgp (Or.inr hr)) hnr

theorem inv_always (hnet : netCheck N = true)
    (hblock : N.routers.all (N.blockRouterCheck (blockOf d) (Uf U) noMenu) = true)
    (ψ : Schedule N.size) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t (i : Fin N.size), Inv U d i (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (Quiet N) (fun k x => Inv U d k x) N.init
    (fun _ => ⟨keepsBlock_empty, by simp [AdminOk, Network.init]⟩)
    (fun i Y x hx hY => inv_update hnet hblock i Y x hx hY) ψ env henv

/-! ## One update -/

theorem g0_update (hnet : netCheck N = true) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Quiet N i x) : G0 N i (N.system.update i Y x) := by
  obtain ⟨hstep, _⟩ := net_facts hnet
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, hupd⟩ := update_okX N hstep i Y #[] (by simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  unfold G0
  rw [hmain]
  simp only [Array.append_assoc]
  exact ⟨_, rfl⟩

theorem origin_step {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    (ho : originOk d r = true) {X : Nat → RouterState} {input : Input} {st : RouterState}
    (hst : r.step N.routers X input = .ok st)
    (hg0 : ∃ rs, (X r.index).main = mainRib (r.base ++ rs)) : Gd d st := by
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgpStep
  have heq2 := congrArg Prod.snd heq
  simp only [] at heq2
  unfold originOk at ho
  simp only [hp] at ho
  obtain ⟨c, hc, ho⟩ := Array.any_eq_true'.mp ho
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ho
  obtain ⟨⟨⟨⟨hcd, hnr⟩, ha⟩, hm⟩, ho⟩ := ho
  obtain ⟨⟨name, mech⟩, hnm, ho⟩ := List.any_eq_true.mp ho
  simp only [] at ho
  split at ho
  · rename_i pol hpol
    split at ho
    · rename_i y hy
      obtain ⟨rs, hrs⟩ := hg0
      have hcm : c ∈ (X r.index).main := by
        rw [hrs]; exact mem_mainRib_zero (Array.mem_append_left _ hc) hnr ha hm
      obtain ⟨y', hy', hyn⟩ := bgpCandidates_orig hcands hnm hpol hcm hy
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy'
      refine ⟨b, ?_, ?_⟩
      · rw [heq2]; exact hb
      · rw [hbn, hyn, redistribute_network hy, hcd]
    · cases ho
  · cases ho

theorem receive_step {r : Router} {p : BgpProcess} (hp : r.bgp = some p) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) (hlink : linkOk N d U r l = true)
    {X : Nat → RouterState} {input : Input} {st : RouterState}
    (hst : r.step N.routers X input = .ok st)
    (hg0 : ∃ rs, (X r.index).main = mainRib (r.base ++ rs))
    (hk : Gd d (X l.sender)) (hkinv : Inv U d l.sender (X l.sender)) : Gd d st := by
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgpStep
  have heq2 := congrArg Prod.snd heq
  simp only [] at heq2
  unfold linkOk at hlink
  split at hlink
  · rename_i k hkr
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hlink
    obtain ⟨⟨⟨hkb, hap⟩, hadv⟩, hall⟩ := hlink
    obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkb
    obtain ⟨rr, hrr, hrrd⟩ := hk
    have hrrU : rr ∈ Uf U l.sender :=
      (Every.ofKeeps hkinv.1).2.2.1 rr hrr (by simp [InBlock, blockOf, hrrd])
    have hone := hall rr hrrU
    have hadm := hkinv.2 rr hrr
    have hnot : (rr.network != d || (!rr.nonRouting && rr.admin == 0)) = false := by
      cases hnr : rr.nonRouting
      · have := hadm hnr
        simp [hrrd]
        omega
      · simp [hrrd]
    rw [Bool.or_assoc, ← Bool.or_assoc (rr.network != d), hnot, Bool.false_or] at hone
    split at hone
    · rename_i e he
      split at hone
      · rename_i z hz
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hkr
        have hexp := exports_mem_adv hxs hpk hap hadv hrr he
        obtain ⟨rs, hrs⟩ := hg0
        have hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true := by
          rw [hrs]; exact resolved_of hone
        obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl k hkr xs hxs e hexp z hz hres
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
        refine ⟨b, ?_, ?_⟩
        · rw [heq2]; exact hb
        · have hyz : y.network = z.network := congrArg Prod.fst hyk
          rw [hbn, hyz]
          rw [(importRoute_network hz).1, (exportRoute_network he).1, hrrd]
      · cases hone
    · cases hone
  · cases hlink

end
/-! ## Eventually stable -/

theorem dest_facts {N : Network} {d : Prefix} {U : Array (Array Route)} {T : Tree}
    (h : destCheckWith N d U T = true) :
    N.routers.all (N.blockRouterCheck (blockOf d) (Uf U) noMenu) = true ∧
    (∀ i : Fin N.size, nodeOk N d U T i N.routers[i] = true) ∧
    (∀ i : Fin N.size, isEdgeB N.routers[i] = true → (T.rank.getD i none).isSome = true) := by
  simp only [destCheckWith, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hb, hn⟩, he⟩ := h
  refine ⟨hb, fun i => ?_, fun i hi => ?_⟩
  · have := hn i i.isLt
    rwa [getD_fin N.routers i i.isLt] at this
  · have := he i i.isLt
    rw [getD_fin N.routers i i.isLt] at this
    have hi' : isEdgeB N.routers[(i : Nat)] = true := hi
    simpa [hi'] using this

theorem linkOk_lt {N : Network} {d : Prefix} {U : Array (Array Route)} {r : Router} {l : BgpLink}
    (h : linkOk N d U r l = true) : l.sender < N.size := by
  unfold linkOk at h
  split at h
  · rename_i k hk
    exact (Array.getElem?_eq_some_iff.mp hk).1
  · cases h

theorem dest_stable {N : Network} {d : Prefix} {U : Array (Array Route)} {T : Tree}
    (hnet : netCheck N = true) (hdc : destCheckWith N d U T = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N d) := by
  obtain ⟨hblock, hnode, hedge⟩ := dest_facts hdc
  obtain ⟨hstep, hfacts⟩ := net_facts hnet
  intro ψ hψ env henv
  have hI := inv_always hnet hblock ψ env henv
  have hG0 : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t → G0 N i (N.system.run ψ env N.init t i) := by
    intro i
    exact eventually_update N.system ψ hψ env N.init i [] (fun _ _ => True) (by simp) (G0 N i)
      (fun t _ => g0_update hnet i _ _ (henv t i))
  have hGd : ∀ m, ∀ i : Fin N.size, T.rank.getD i none = some m →
      ∃ T', ∀ t, T' ≤ t → Gd d (N.system.run ψ env N.init t i) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro i hi
      have hn := hnode i
      obtain ⟨hidx, hbgp, _⟩ := hfacts i
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hbgp
      unfold nodeOk at hn
      rw [hi] at hn
      match m, hn with
      | 0, hn =>
        refine eventually_update N.system ψ hψ env N.init i [i] (fun k x => G0 N k x)
          (fun k hk => by simp at hk; subst hk; exact hG0 k) (Gd d) (fun t hK => ?_)
        obtain ⟨st, hst, hupd⟩ := update_okX N hstep i _ (env t i) (by rw [henv t i]; simp)
        rw [hupd]
        refine origin_step hp hn hst ?_
        rw [hidx, states_fin']
        exact hK i (by simp)
      | m + 1, hn =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
        obtain ⟨⟨hli, hrk⟩, hlink⟩ := hn
        generalize hl : N.routers[i].bgpLinks.getD (T.parent.getD (↑i) 0) default = l at hrk hlink
        have hlmem : l ∈ N.routers[i].bgpLinks := by
          rw [← hl, getD_fin _ _ hli]; exact Array.getElem_mem _
        have hlt := linkOk_lt hlink
        obtain ⟨rk, hrk', hrkm⟩ : ∃ rk, T.rank.getD l.sender none = some rk ∧ rk ≤ m := by
          cases h : T.rank.getD l.sender none with
          | none => rw [h] at hrk; cases hrk
          | some rk => rw [h] at hrk; exact ⟨rk, rfl, by simpa using hrk⟩
        let kk : Fin N.size := ⟨l.sender, hlt⟩
        have hne : i ≠ kk := by
          intro h
          have : (i : Nat) = l.sender := congrArg Fin.val h
          rw [this, hrk'] at hi
          cases hi
          omega
        obtain ⟨T1, hT1⟩ := ih rk (by omega) kk hrk'
        obtain ⟨T0, hT0⟩ := hG0 i
        refine eventually_update N.system ψ hψ env N.init i [i, kk]
          (fun k x => (k = i → G0 N k x) ∧ (k = kk → Gd d x)) ?_ (Gd d) (fun t hK => ?_)
        · intro k hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact ⟨T0, fun t ht => ⟨fun _ => hT0 t ht, fun h => absurd h hne⟩⟩
          · exact ⟨T1, fun t ht => ⟨fun h => absurd h.symm hne, fun _ => hT1 t ht⟩⟩
        · obtain ⟨st, hst, hupd⟩ := update_okX N hstep i _ (env t i) (by rw [henv t i]; simp)
          rw [hupd]
          refine receive_step hp hlmem hlink hst ?_ ?_ ?_
          · rw [hidx, states_fin']
            exact (hK i (by simp)).1 rfl
          · rw [states_lt' N _ l.sender hlt]
            exact (hK kk (by simp)).2 rfl
          · rw [states_lt' N _ l.sender hlt]
            exact hI _ kk
  obtain ⟨T0, hT0⟩ := eventually_all (fun i t => IsEdge N i → Gd d (N.system.run ψ env N.init t i))
    (fun i => by
      by_cases he : IsEdge N i
      · have he' : isEdgeB N.routers[i] = true := by
          have : tier N.routers[(i : Nat)].config.hostname = some 0 := he
          simp [isEdgeB, this]
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hedge i he')
        obtain ⟨T', hT'⟩ := hGd m i hm
        exact ⟨T', fun t ht _ => hT' t ht⟩
      · exact ⟨0, fun t _ h => absurd h he⟩)
  exact ⟨T0, fun t ht i hi => hT0 t ht i hi⟩

end FatTree.Trial
