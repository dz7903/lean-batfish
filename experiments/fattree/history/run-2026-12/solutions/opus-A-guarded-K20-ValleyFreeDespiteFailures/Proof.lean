import experiments.fattree.runs.trial.Compute
import experiments.fattree.runs.trial.Eventually
import experiments.fattree.runs.trial.Pigeon

/-! The proof, from the computed checks. -/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial LeanBatfish.Theory

set_option maxRecDepth 100000

/-! ## Checks -/

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem allChecks_ok : allChecks = true := by native_decide

theorem admin_ok : network.routers.all adminB = true := by native_decide

theorem e0_lt : e0 < network.size := by native_decide

theorem origin_ok : originB (routerAt network ⟨e0, e0_lt⟩) = true := by native_decide

theorem index_ok : (List.finRange network.size).all
    (fun i => (routerAt network i).index == i.val) = true := by native_decide

theorem noself_ok : (List.finRange network.size).all
    (fun i => (routerAt network i).bgpLinks.all fun l => l.sender != i.val) = true := by native_decide

theorem e0_edge : edgeB ⟨e0, e0_lt⟩ = true := by native_decide

/-! ## Unpacking the checks -/

theorem finRange_all {n : Nat} {f : Fin n → Bool} (h : (List.finRange n).all f = true) (i : Fin n) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem block_ok (i : Fin network.size) :
    network.blockRouterCheck block U menu (routerAt network i) = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  exact Array.all_eq_true'.mp h.1.1 _ (Array.getElem_mem i.isLt)

theorem vf_ok (i : Fin network.size) : ∀ u ∈ U i.val, block u.network = true → vfB network i u = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  intro u hu hb
  have := Array.all_eq_true'.mp (finRange_all h.1.2 i) u hu
  simpa [hb] using this

theorem paths_ok (i : Fin network.size) (he : edgeB i = true) (hne : i.val ≠ e0) : pathsOkB i = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  have := finRange_all h.2 i
  simpa [he, hne] using this

theorem index_eq (i : Fin network.size) : (routerAt network i).index = i.val := by
  simpa using finRange_all index_ok i

theorem adminB_spec {r : Router} (h : adminB r = true) :
    r.config.keepsAdmin = true ∧ r.announcements = #[] ∧
    (∀ p, r.bgp = some p → p.aggregates = #[]) ∧
    (∀ e ∈ r.externalPeers, 20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
    (∀ l ∈ r.bgpLinks, 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) := by
  simp only [adminB, Bool.and_eq_true, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro p hp; rw [hp] at h3; simpa using h3
  · intro e he; simpa using Array.all_eq_true'.mp h4 e he
  · intro l hl; simpa using Array.all_eq_true'.mp h5 l hl

theorem admin_at (i : Fin network.size) : adminB (routerAt network i) = true :=
  Array.all_eq_true'.mp admin_ok _ (Array.getElem_mem i.isLt)

/-! ## The invariant -/

theorem states_at (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_keeps {Y : Fin network.size → RouterState}
    (hY : ∀ k : Fin network.size, KeepsBlock block (U k.val) (Y k)) (k : Nat) :
    KeepsBlock block (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem update_eq (i : Fin network.size) (Y : network.system.States) {x : Input} (hx : x = #[]) :
    ∃ st, (routerAt network i).step network.routers (network.states Y) x = .ok st ∧
      network.system.update i Y x = st :=
  update_ok network stepCheck_ok i Y x (by subst hx; simp)

theorem keeps_update (i : Fin network.size) (Y : network.system.States) {x : Input} (hx : x = #[])
    (hY : ∀ k : Fin network.size, KeepsBlock block (U k.val) (Y k)) :
    KeepsBlock block (U i.val) (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y hx
  rw [heq]
  have := step_block (menu := menu) hst (block_ok i)
    (states_keeps hY _) (by intro a ha; rw [hx] at ha; simp at ha)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rwa [index_eq] at this

theorem inv (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t (i : Fin network.size), KeepsBlock block (U i.val) (network.system.run ψ env network.init t i) :=
  network.system.run_invariant_adm (Quiet network) (fun i x => KeepsBlock block (U i.val) x)
    network.init (fun _ => keepsBlock_empty) (fun i Y x hx hY => keeps_update i Y hx hY) ψ env henv

/-! ## One update -/

def QA (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib ((routerAt network i).base ++ rs)

def QB (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ bestLike r = true

theorem qa_update (i : Fin network.size) (Y : network.system.States) {x : Input} (hx : x = #[]) :
    QA i (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y hx
  rw [heq]
  exact step_main_shape hst

theorem qb_of_step (i : Fin network.size) (Y : network.system.States) {x : Input} {st : RouterState}
    (hst : (routerAt network i).step network.routers (network.states Y) x = .ok st)
    {p : BgpProcess} (hp : (routerAt network i).bgp = some p)
    (hcand : ∀ cands, (routerAt network i).bgpCandidates network.routers p (network.states Y)
      (network.states Y (routerAt network i).index)
      (Rib.ofRoutes (network.states Y (routerAt network i).index).main) x = .ok cands →
      ∃ c ∈ cands, c.network = FatTree.dst) : QB st := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcn⟩ := hcand cands hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y (routerAt network i).index).main)
      (network.states Y (routerAt network i).index).bgp cands).2 := congrArg Prod.snd heq
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (routerAt network i).index).main)
    (old := (network.states Y (routerAt network i).index).bgp) hcm
  have hbc := mem_selectBgp (Or.inr hb)
  obtain ⟨h1, h2, h3, h4, h5⟩ := adminB_spec (admin_at i)
  have hadm := bgpCandidates_admin hc h1 h2 (h3 p hp) h4 h5 b hbc
  refine ⟨b, hbest ▸ hb, hbn.trans hcn, ?_⟩
  unfold bestLike
  cases hnr : b.nonRouting
  · have := hadm hnr
    simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true']
    exact decide_eq_false (by omega)
  · rfl

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial LeanBatfish.Theory

theorem block_dst {r : Route} (h : r.network = FatTree.dst) : block r.network = true := by
  simp [block, h]

/-- `edge0_0` selects a route for the destination once it has its connected routes. -/
theorem qb_origin (Y : network.system.States) {x : Input} (hx : x = #[])
    (hA : QA ⟨e0, e0_lt⟩ (Y ⟨e0, e0_lt⟩)) : QB (network.system.update ⟨e0, e0_lt⟩ Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq ⟨e0, e0_lt⟩ Y hx
  rw [heq]
  have ho := origin_ok
  unfold originB at ho
  split at ho
  · rename_i p hp
    obtain ⟨⟨name, mech⟩, hpm, ho⟩ := List.any_eq_true.mp ho
    simp only at ho
    split at ho
    · rename_i pol hpol
      obtain ⟨c0, hc0, ho⟩ := Array.any_eq_true'.mp ho
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho
      obtain ⟨⟨⟨ha, hm⟩, hnr⟩, ho⟩ := ho
      split at ho
      · rename_i y hy
        apply qb_of_step _ Y hst hp
        intro cands hc
        have hold : network.states Y (routerAt network ⟨e0, e0_lt⟩).index = Y ⟨e0, e0_lt⟩ := by
          rw [index_eq]; exact states_at Y _
        rw [hold] at hc
        obtain ⟨rs, hrs⟩ := hA
        have hmem : c0 ∈ (Y ⟨e0, e0_lt⟩).main := by
          rw [hrs]; exact mem_mainRib_base hc0 ha hm hnr
        obtain ⟨c, hc, hcn⟩ := bgpCandidates_originated hc hpm hpol hmem hy
        exact ⟨c, hc, hcn.trans (by simpa using ho)⟩
      · cases ho
    · cases ho
  · cases ho

/-- A router selects a route for the destination when a neighbor over a link that passes does. -/
theorem qb_link {i k : Fin network.size} (hstep : stepB k i = true) (Y : network.system.States)
    {x : Input} (hx : x = #[]) (hA : QA i (Y i)) (hB : QB (Y k))
    (hK : KeepsBlock block (U k.val) (Y k)) : QB (network.system.update i Y x) := by
  unfold stepB at hstep
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hstep
  obtain ⟨_, hstep⟩ := hstep
  obtain ⟨l, hl, hlk⟩ := Array.any_eq_true'.mp hstep
  simp only [Bool.and_eq_true, beq_iff_eq] at hlk
  obtain ⟨hsend, hpass⟩ := hlk
  unfold passB at hpass
  split at hpass
  · rename_i kr hkr
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hpass
    obtain ⟨⟨⟨⟨⟨p, hp⟩, ⟨pk, hpk⟩⟩, hap⟩, hadv⟩, hall⟩ := hpass
    obtain ⟨r, hr, hrn, hrl⟩ := hB
    have hrU : r ∈ U k.val := (Every.ofKeeps hK).2.2.1 r hr (block_dst hrn)
    have hrc := Array.all_eq_true'.mp hall r (by rw [hsend]; exact hrU)
    simp only [block_dst hrn, hrl, Bool.not_true, Bool.false_or] at hrc
    split at hrc
    · rename_i y hy
      split at hrc
      · rename_i z hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hrc
        obtain ⟨hzn, hzres⟩ := hrc
        obtain ⟨st, hst, heq⟩ := update_eq i Y hx
        rw [heq]
        apply qb_of_step i Y hst hp
        intro cands hc
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkr
        have hYk : network.states Y l.sender = Y k := by rw [hsend]; exact states_at Y k
        rw [hYk] at hxs
        have hyxs := exports_mem' hxs hpk hap hadv hr hy
        rw [← hYk] at hxs
        have hold : network.states Y (routerAt network i).index = Y i := by
          rw [index_eq]; exact states_at Y _
        rw [hold] at hc
        obtain ⟨rs, hrs⟩ := hA
        have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
          rw [hrs]; exact resolvedIn_of hzres
        obtain ⟨c, hc, hck⟩ := (bgpCandidates_mem hc).2 l hl kr hkr xs hxs y hyxs z hz hres
        refine ⟨c, hc, ?_⟩
        have := congrArg Prod.fst hck
        simp only [sourceKey] at this
        rw [this, hzn]
      · cases hrc
    · cases hrc
  · cases hpass

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial LeanBatfish.Theory

abbrev Sys := network.system

theorem no_self_link (w : Fin network.size) : ¬ FatTree.Link network w w := by
  intro ⟨l, hl, hs⟩
  have := Array.all_eq_true'.mp (finRange_all noself_ok w) l hl
  simp only [bne_iff_ne, ne_eq] at this
  exact this hs

theorem not_self_failed (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (b : Fin network.size) :
    (b, b) ∉ FatTree.bothWays network F := by
  intro h
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨u, v⟩, hf, h⟩ := h
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    exact no_self_link _ (hF _ hf)

section
variable (F : List (Fin network.size × Fin network.size))
  (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2)
  (ψ : Schedule network.size) (hψ : ψ.FairExcept (FatTree.bothWays network F))
  (env : Sys.Env) (henv : ∀ t i, Quiet network i (env t i))
include hF hψ henv

theorem ef_QA (i : Fin network.size) : EF Sys ψ env network.init i (QA i) :=
  ef_step Sys ψ env network.init i (hψ.1 i) [] (by simp) (fun _ _ => True) (by simp)
    (fun i x => KeepsBlock block (U i.val) x) (inv ψ env henv) (fun x => x = #[]) (henv · i) _
    (fun Y _ hx _ _ => qa_update i Y hx)

theorem ef_origin : EF Sys ψ env network.init ⟨e0, e0_lt⟩ QB :=
  ef_step Sys ψ env network.init _ (hψ.1 _) [⟨e0, e0_lt⟩]
    (by intro k hk; simp at hk; subst hk; exact hψ.2 _ _ (not_self_failed F hF _))
    (fun k => QA k) (by intro k hk; simp at hk; subst hk; exact ef_QA F hF ψ hψ env henv _)
    (fun i x => KeepsBlock block (U i.val) x) (inv ψ env henv) (fun x => x = #[]) (henv · _) _
    (fun Y _ hx hP _ => qb_origin Y hx (hP _ (by simp)))

theorem ef_link (a b : Fin network.size) (hab : stepB a b = true)
    (halive : (a, b) ∉ FatTree.bothWays network F) (ha : EF Sys ψ env network.init a QB) :
    EF Sys ψ env network.init b QB := by
  have hne : a ≠ b := by
    intro h; subst h; simp [stepB] at hab
  refine ef_step Sys ψ env network.init b (hψ.1 b) [b, a] ?_
    (fun k x => QA k x ∧ (k = a → QB x)) ?_
    (fun i x => KeepsBlock block (U i.val) x) (inv ψ env henv) (fun x => x = #[]) (henv · b) _
    (fun Y _ hx hP hI => qb_link hab Y hx (hP b (by simp)).1 ((hP a (by simp)).2 rfl) (hI a))
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact hψ.2 _ _ (not_self_failed F hF _)
    · exact hψ.2 _ _ halive
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact EF.mono Sys (ef_QA F hF ψ hψ env henv k) (fun x hx => ⟨hx, fun h => absurd h.symm hne⟩)
    · exact EF.mono Sys (EF.and Sys (ef_QA F hF ψ hψ env henv k) ha) (fun x hx => ⟨hx.1, fun _ => hx.2⟩)

theorem ef_path : ∀ (p : List (Fin network.size)) (a : Fin network.size),
    EF Sys ψ env network.init a QB → chainB (a :: p) = true →
    (∀ e ∈ links (a :: p), e ∉ FatTree.bothWays network F) →
    ∀ e, (a :: p).getLast? = some e → EF Sys ψ env network.init e QB := by
  intro p
  induction p with
  | nil =>
    intro a ha _ _ e he
    simp at he; subst he; exact ha
  | cons b q ih =>
    intro a ha hc halive e he
    have hl : links (a :: b :: q) = (a, b) :: links (b :: q) := rfl
    unfold chainB at hc
    rw [hl, List.all_cons, Bool.and_eq_true] at hc
    rw [hl] at halive
    have hb := ef_link F hF ψ hψ env henv a b hc.1 (halive _ List.mem_cons_self) ha
    exact ih b hb hc.2 (fun e he => halive e (List.mem_cons_of_mem _ he)) e
      (by simpa using he)

end

/-! ## Pigeonhole: some path survives -/

def hits (p : List (Fin network.size)) (f : Fin network.size × Fin network.size) : Prop :=
  ∃ e ∈ links p, e = f ∨ e = (f.2, f.1)

theorem pairwise_of_pairwiseB {α : Type} {r : α → α → Bool} :
    ∀ {l : List α}, pairwiseB r l = true → l.Pairwise (fun a b => r a b = true)
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (pairwise_of_pairwiseB h.2)

theorem disj_of_disjB {p q : List (Fin network.size)} (h : disjB p q = true) :
    ∀ f, hits p f → hits q f → False := by
  intro f ⟨e1, he1, h1⟩ ⟨e2, he2, h2⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h e1 he1) e2 he2
  obtain ⟨a, b⟩ := e1
  obtain ⟨c, d⟩ := e2
  obtain ⟨u, v⟩ := f
  simp only [Prod.mk.injEq] at h1 h2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    ne_eq] at this
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem survivor (F : List (Fin network.size × Fin network.size)) (hk : F.length ≤ 9)
    (e : Fin network.size) (he : pathsOkB e = true) :
    ∃ p ∈ pathsOf e, (∀ x ∈ links p, x ∉ FatTree.bothWays network F) := by
  unfold pathsOkB at he
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨hlen, _⟩, hpw⟩ := he
  apply Classical.byContradiction
  intro hno
  have hall : ∀ p ∈ pathsOf e, ∃ f ∈ F, hits p f := by
    intro p hp
    apply Classical.byContradiction
    intro hnf
    apply hno
    refine ⟨p, hp, fun x hx hxF => hnf ?_⟩
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hxF
    obtain ⟨⟨u, v⟩, hf, hx'⟩ := hxF
    exact ⟨(u, v), hf, x, hx, by rcases hx' with h | h <;> simp [h]⟩
  have := pigeon hits (pathsOf e) F
    ((pairwise_of_pairwiseB hpw).imp fun h => disj_of_disjB h) hall
  omega

end FatTree.Guarded.K20.Trial
