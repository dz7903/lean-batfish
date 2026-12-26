import experiments.fattree.runs.trial.CB

/-!
# Soundness of the checks: the CB-graph of a destination

When `checkB D` holds, the definitions of `CB.lean` form a `SystemCBGraph` of the network
(`graph`), and `stable` concludes with `SystemCBGraph.eventuallyStable` that every edge router
eventually selects a BGP route for the destination, forever.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning LeanBatfish.Theory
open IndexedCBGraph


variable {N : Network} (D : Dest N)
theorem states_fin (Y : N.system.States) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]
  rfl

theorem keeps_states {Y : N.system.States} (hY : ∀ w, Inv D w (Y w)) (n : Nat) :
    KeepsBlock (blk D.d) (D.Ux n) (N.states Y n) := by
  unfold Network.states
  by_cases hn : n < N.size
  · simp only [hn, ↓reduceDIte]; exact (hY ⟨n, hn⟩).1
  · simp only [hn, ↓reduceDIte]; exact keepsBlock_empty

theorem check_parts (h : checkB D = true) :
    N.stepCheckT = true ∧ (∀ v, routerB D v = true) ∧ originB D = true ∧
      (∀ e ∈ finEdges D, edgeB D e.1 e.2 = true) ∧ connB D = true := by
  simp only [checkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, fun v => h2 v (List.mem_finRange v), h3, h4, h5⟩

theorem router_parts {v : Fin N.size} (h : routerB D v = true) :
    N.routers[v].index = v.val ∧ N.routers[v].announcements = #[] ∧
      (∀ p, N.routers[v].bgp = some p → p.aggregates = #[]) ∧
      N.blockRouterCheck (blk D.d) D.Ux (fun _ _ => #[]) N.routers[v] = true := by
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun p hp => ?_, h4⟩
  rw [hp] at h3
  simpa using h3

/-! ## The verification conditions -/

theorem inv_update (h : checkB D = true) (v : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv D w (Y w)) : Inv D v (N.system.update v Y x) := by
  obtain ⟨hstep, hr, -, -, -⟩ := check_parts D h
  obtain ⟨hidx, hann, hagg, hblock⟩ := router_parts D (hr v)
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_okT N hstep v Y #[] (by simp)
  rw [heq]
  refine ⟨?_, ?_⟩
  · have := step_block hst hblock (by rw [hidx]; exact keeps_states D hY v) (by simp)
      (fun l _ => keeps_states D hY _) (fun l _ => keeps_states D hY _)
      (fun l _ => keeps_states D hY _)
    rwa [hidx] at this
  · intro y hy
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    cases hp : N.routers[v].bgp with
    | none =>
      unfold Router.bgpStep at hbgp
      simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbgp
      rw [← hbgp.2] at hy
      simp at hy
    | some p =>
      obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
      have h2 := congrArg Prod.snd hres
      simp only at h2
      rw [h2] at hy
      exact cands_not_connected hc hann (hagg p hp) y (mem_selectBgp (Or.inr hy))

theorem root_update (h : checkB D = true) : ∀ r ∈ roots D, ∀ (Y : N.system.States) x,
    Quiet N r.router x → (∀ w, Inv D w (Y w)) → (∀ j ∈ r.own, Q D r.router j (Y r.router)) →
    Q D r.router r.concl (N.system.update r.router Y x) := by
  obtain ⟨hstep, hr, horig, -, -⟩ := check_parts D h
  intro r hrm Y x hx hY hown
  have hx' : x = #[] := hx
  subst hx'
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hrm
  rcases hrm with ⟨v, rfl⟩ | hrm
  · obtain ⟨st, hst, heq⟩ := update_okT N hstep v Y #[] (by simp)
    rw [heq]
    obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    show (∃ rs, st.main = mainRib rs) ∧ ∀ c ∈ connR N.routers[v], c ∈ st.main
    refine ⟨⟨_, hmain⟩, fun c hc => ?_⟩
    rw [hmain]
    simp only [connR, Array.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨hcb, ⟨⟨ha, hm⟩, hnr⟩, _⟩ := hc
    exact mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hcb))))) hnr ha hm
  · split at hrm
    case isFalse => simp at hrm
    rename_i ho
    simp only [List.mem_singleton] at hrm
    subst hrm
    simp only at hown ⊢
    obtain ⟨⟨rs, hrs⟩, hconn⟩ := hown 0 (by simp)
    obtain ⟨hidx, _, _, _⟩ := router_parts D (hr ⟨D.o, ho⟩)
    obtain ⟨st, hst, heq⟩ := update_okT N hstep ⟨D.o, ho⟩ Y #[] (by simp)
    rw [heq]
    show ∃ b ∈ st.bgpBest, b.network = D.d
    unfold originB at horig
    rw [dite_eq_left_of_eq_true (eq_true ho)] at horig
    simp only at horig
    split at horig
    case h_2 => cases horig
    rename_i p hp
    simp only [List.any_eq_true] at horig
    obtain ⟨⟨name, mech⟩, hnm, hrest⟩ := horig
    simp only at hrest
    split at hrest
    case h_2 => cases hrest
    rename_i pol hpol
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hrest
    obtain ⟨c, hc, hcd, hred⟩ := hrest
    split at hred
    case h_2 => cases hred
    rename_i y hy
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
    have hcm : c ∈ (N.states Y N.routers[(⟨D.o, ho⟩ : Fin N.size)].index).main := by
      rw [hidx, states_fin]
      exact hconn c hc
    obtain ⟨c', hc', hc'n⟩ := cand_of_redistribute hcands hnm hpol hcm hy
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (N.states Y N.routers[(⟨D.o, ho⟩ : Fin N.size)].index).main)
      (old := (N.states Y N.routers[(⟨D.o, ho⟩ : Fin N.size)].index).bgp) hc'
    have h2 := congrArg Prod.snd hres
    simp only at h2
    refine ⟨b, h2 ▸ hb, ?_⟩
    rw [hbn, hc'n, redistribute_network hy, hcd]

theorem edge_update (h : checkB D = true) : ∀ e ∈ edges D, ∀ (Y : N.system.States) x,
    Quiet N e.dst x → (∀ w, Inv D w (Y w)) → Q D e.src e.prem (Y e.src) →
    (∀ j ∈ e.own, Q D e.dst j (Y e.dst)) → Q D e.dst e.concl (N.system.update e.dst Y x) := by
  obtain ⟨hstep, hr, -, hedges, -⟩ := check_parts D h
  intro e hem Y x hx hY hprem hown
  have hx' : x = #[] := hx
  subst hx'
  simp only [edges, List.mem_map] at hem
  obtain ⟨⟨j, i⟩, hji, rfl⟩ := hem
  have hedge := hedges _ hji
  simp only at hedge hprem hown ⊢
  simp only [edgeB, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists,
    Array.any_eq_true', beq_iff_eq, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hedge
  obtain ⟨⟨⟨_, ⟨pr, hpr⟩⟩, ⟨pk, hpk⟩⟩, l, hl, ⟨⟨hsender, hadv⟩, hadd⟩, hall⟩ := hedge
  obtain ⟨r0, hr0, hr0d⟩ := hprem
  obtain ⟨⟨rs, hrs⟩, hconn⟩ := hown 0 (by simp)
  -- The best path of `j` for the destination is one of `U j`, and not connected.
  have hr0U : r0 ∈ D.Ux j.val :=
    (Every.ofKeeps (hY j).1).2.2.1 r0 hr0 (by simp [InBlock, blk, hr0d])
  have hr0c := (hY j).2 r0 hr0
  have hg : goodEdge N.routers[j] N.routers[i] l r0 = true := by
    rcases hall r0 hr0U with (h1 | h1) | h1
    · simp [blk, hr0d] at h1
    · exact absurd (by simpa using h1) hr0c
    · exact h1
  unfold goodEdge at hg
  split at hg
  case h_2 => cases hg
  rename_i y hexp
  split at hg
  case h_2 => cases hg
  rename_i z himp
  -- The update of `i`.
  obtain ⟨hidx, _, _, _⟩ := router_parts D (hr i)
  obtain ⟨st, hst, heq⟩ := update_okT N hstep i Y #[] (by simp)
  rw [heq]
  show ∃ b ∈ st.bgpBest, b.network = D.d
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hpr hbgp
  have hk : N.routers[l.sender]? = some N.routers[j] := by
    rw [hsender]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsY : N.states Y l.sender = Y j := by rw [hsender, states_fin]
  rw [hsY] at hxs
  have hyx : y ∈ xs := exports_mem_adv hxs hpk hadd hadv hr0 hexp
  have hresIn : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
    rw [hidx, states_fin, hrs]
    unfold resolvedBy at hg
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hg
      simp only [Bool.or_eq_true, Array.any_eq_true', beq_iff_eq] at hg ⊢
      rcases hg with hg | ⟨c, hc, hcn⟩
      · exact Or.inl hg
      · right
        have hcm := hconn c hc
        rw [hrs] at hcm
        simp only [connR, Array.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        exact resolvable_mainRib hcm hc.2.2 c.network.len.isLt hcn
    · rfl
  have hY' : N.states Y l.sender = Y j := hsY
  obtain ⟨y', hy', hsk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hY']; exact hxs) y
    hyx z himp hresIn
  have hy'n : y'.network = z.network := congrArg Prod.fst hsk
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy'
  have h2 := congrArg Prod.snd hres
  simp only at h2
  refine ⟨b, h2 ▸ hb, ?_⟩
  rw [hbn, hy'n, (importRoute_network himp).1, (exportRoute_network hexp).1, hr0d]

/-! ## The CB-graph and its conclusion -/

def graph (h : checkB D = true) : SystemCBGraph N.system (Quiet N) Nat {} where
  Inv := Inv D
  Q := Q D
  roots := roots D
  edges := edges D
  edge_ne e he := by
    obtain ⟨-, -, -, hedges, -⟩ := check_parts D h
    simp only [edges, List.mem_map] at he
    obtain ⟨⟨j, i⟩, hji, rfl⟩ := he
    have hedge := hedges _ hji
    simp only [edgeB, Bool.and_eq_true, bne_iff_ne] at hedge
    exact hedge.1.1.1
  inv_empty v := ⟨keepsBlock_empty, by simp⟩
  inv_update := inv_update D h
  root_update := root_update D h
  edge_update := edge_update D h

theorem avoiding_nil {α : Type} {n : Nat} (links : α → List (Fin n × Fin n)) (l : List α) :
    avoiding links [] l = l := by
  simp [avoiding]

theorem stable (h : checkB D = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N D.d) := by
  obtain ⟨-, -, -, -, hconnB⟩ := check_parts D h
  refine (graph D h).eventuallyStable (X := N.init) (fun v => ⟨keepsBlock_empty, by simp [Network.init]⟩)
    (targets N) ?_ _ ?_
  · intro f hf
    have hc := List.all_eq_true.mp hconnB f hf
    have := connected_of_chainsOk (F := []) hc [] (by simp) (by simp)
    rwa [avoiding_nil, avoiding_nil] at this
  · intro Y _ hQ i hi
    have hmem : (i, 1) ∈ targets N := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Prod.mk.injEq,
        and_true]
      exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
    obtain ⟨r, hr, hrd⟩ := hQ _ hmem
    exact ⟨r, hr, hrd⟩

end FatTree.Trial
