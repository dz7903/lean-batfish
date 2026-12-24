import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Dyn
import experiments.fattree.runs.trial.RLemmas

/-!
# The proof, for any network that passes the checks
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

section
variable {M : Network} {U : Nat → Array Route} {o : Nat} {d f : Nat → Nat}

theorem checks (h : allChecks M U o d f = true) :
    c1 M = true ∧ c2 M = true ∧ c3 M U = true ∧ c4 M = true ∧ c5 M = true ∧
      c6 M U o = true ∧ c7 M U o = true ∧ c8 M U o d f = true ∧ c9 M U = true := by
  simpa only [allChecks, Bool.and_eq_true, and_assoc] using h

/-- The invariant: the routes for the destination are among `U`, and all routes forward. -/
def Inv (M : Network) (U : Nat → Array Route) (i : Fin M.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U i.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd {} := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_inv {Y : Fin M.size → RouterState} (hY : ∀ k, Inv M U k (Y k)) (j : Nat) :
    KeepsBlock blk (U j) (M.states Y j) ∧ AllFwd (M.states Y j) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_fin (Y : Fin M.size → RouterState) (k : Fin M.size) : M.states Y k.val = Y k := by
  unfold Network.states
  simp

theorem idx (h4 : c4 M = true) (i : Fin M.size) : M.routers[i].index = i.val := by
  unfold c4 at h4
  simp only [List.all_eq_true, beq_iff_eq] at h4
  exact h4 i (List.mem_finRange i)

theorem bgp_of (h5 : c5 M = true) (r : Router) (hr : r ∈ M.routers) :
    ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  unfold c5 at h5
  simp only [Array.all_eq_true'] at h5
  have := h5 r hr
  split at this
  · rename_i p hp; exact ⟨p, hp, by simpa using this⟩
  · cases this

theorem update_eq (h1 : c1 M = true) (i : Fin M.size) (Y : Fin M.size → RouterState) :
    ∃ st, M.routers[i].step M.routers (M.states Y) #[] = .ok st ∧
      M.system.update i Y #[] = st :=
  update_ok M h1 i Y #[] (by simp)

theorem inv_step (h2 : c2 M = true) (h3 : c3 M U = true) (h4 : c4 M = true) {i : Fin M.size}
    {Y : Fin M.size → RouterState} (hY : ∀ k, Inv M U k (Y k)) {st : RouterState}
    (hst : M.routers[i].step M.routers (M.states Y) #[] = .ok st) : Inv M U i st := by
  have hmem : M.routers[i] ∈ M.routers := Array.getElem_mem _
  refine ⟨?_, ?_⟩
  · have hc : M.blockRouterCheck blk U (fun _ _ => #[]) M.routers[i] = true := by
      unfold c3 at h3; simp only [Array.all_eq_true'] at h3; exact h3 _ hmem
    have := step_block (U := U) (menu := fun _ _ => #[]) hst hc (states_inv hY _).1 (by simp)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [idx h4 i] at this
  · have hc : fwdRouterB M.routers[i] = true := by
      unfold c2 at h2; simp only [Array.all_eq_true'] at h2; exact h2 _ hmem
    exact step_fwd hst hc (fun k => (states_inv hY k).2) (by simp)

/-- The main RIB was built by an update: it is the selection among routes that include the
router's base routes. -/
def MainOK (M : Network) (i : Fin M.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ M.routers[i].base, c ∈ rs

theorem mainOK_step {i : Fin M.size} {X : Nat → RouterState} {st : RouterState}
    (hst : M.routers[i].step M.routers X #[] = .ok st) : MainOK M i st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => by
    simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩

theorem resolved {i : Fin M.size} {x : RouterState} (hm : MainOK M i x) (hf : AllFwd x)
    {c z : Route} (hc : c ∈ M.routers[i].base) (hcnr : c.nonRouting = false)
    (hcov : coverB' c z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hrs, hbase⟩ := hm
  rw [hrs]
  refine resolved_of_cover (hbase c hc) hcnr (fun y hy => ?_) hcov
  rw [← hrs] at hy
  exact hf.tables.1 y hy

/-- The router selects a route for the destination that it sends to its neighbors. -/
def Live (M : Network) (i : Fin M.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ keepB M.routers[i] x r = true ∧ protoB r = true

theorem inU_mem {Uk : Array Route} {test : Route → Bool} (h : inU blk Uk test = true)
    {x : Route} (hx : x ∈ Uk) (hin : x.network = FatTree.dst) : test x = true :=
  of_inU h hx (by simp [InBlock, blk, hin])

theorem keeps_mem {Uk : Array Route} {x : RouterState} (h : KeepsBlock blk Uk x) {r : Route}
    (hr : r ∈ x.bgpBest) (hin : r.network = FatTree.dst) : r ∈ Uk :=
  h.1 r (by simp [hr]) (by simp [InBlock, blk, hin])

theorem keeps_mem_main {Uk : Array Route} {x : RouterState} (h : KeepsBlock blk Uk x) {r : Route}
    (hr : r ∈ x.main) (hin : r.network = FatTree.dst) : r ∈ Uk :=
  h.1 r (by simp [hr]) (by simp [InBlock, blk, hin])

theorem c6_at (h6 : c6 M U o = true) {i : Fin M.size} (hio : i.val ≠ o) :
    M.routers[i].base.all (outsideB blk ·.network) = true ∧
      inU blk (U i) (fun y => !y.nonRouting) = true ∧ inU blk (U i) protoB = true := by
  unfold c6 at h6
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h6
  rcases h6 i (List.mem_finRange i) with h | h
  · exact absurd h hio
  · exact ⟨h.1.1, h.1.2, h.2⟩

/-- **A router fed by a live neighbor is live after it updates.** -/
theorem live_fed (h1 : c1 M = true) (h2 : c2 M = true) (h3 : c3 M U = true) (h4 : c4 M = true)
    (h5 : c5 M = true) (h6 : c6 M U o = true) {i : Fin M.size} (hio : i.val ≠ o)
    {l : BgpLink} (hl : l ∈ M.routers[i].bgpLinks) (hpass : linkPass M U M.routers[i] l = true)
    (hs : l.sender < M.size) {Y : Fin M.size → RouterState} (hY : ∀ k, Inv M U k (Y k))
    (hlive : Live M ⟨l.sender, hs⟩ (Y ⟨l.sender, hs⟩)) (hmain : MainOK M i (Y i)) :
    Live M i (M.system.update i Y #[]) := by
  obtain ⟨st, hst, hup⟩ := update_eq h1 i Y
  rw [hup]
  have hmem : M.routers[i] ∈ M.routers := Array.getElem_mem _
  obtain ⟨p, hp, hmp⟩ := bgp_of h5 _ hmem
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  unfold linkPass at hpass
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpass
  obtain ⟨hadd, hk⟩ := hpass
  split at hk
  case h_2 => cases hk
  rename_i k hkget
  have hkeq : k = M.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hs] at hkget
    exact (Option.some.inj hkget).symm
  obtain ⟨bs, hbs, hbsn, hkeep, hbsp⟩ := hlive
  have hsY : M.states Y l.sender = Y ⟨l.sender, hs⟩ := states_fin Y ⟨l.sender, hs⟩
  have hbsU : bs ∈ U l.sender := keeps_mem (hY ⟨l.sender, hs⟩).1 hbs hbsn
  have hpb := inU_mem hk hbsU hbsn
  simp only [hbsp, Bool.not_true, Bool.false_or] at hpb
  unfold passB at hpb
  split at hpb
  case h_2 => cases hpb
  rename_i e hexp
  split at hpb
  case h_2 => cases hpb
  rename_i z himp
  obtain ⟨c, hcb, hcc⟩ := Array.any_eq_true'.mp hpb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcc
  obtain ⟨hcnr, hcov⟩ := hcc
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkget
  obtain ⟨pk, hpk, _⟩ := bgp_of h5 k (Array.mem_of_getElem? hkget)
  have he : e ∈ xs := exports_mem' hxs hpk hadd (by rw [hsY]; exact hbs)
    (by rw [hsY, hkeq]; exact hkeep) hexp
  have hres : resolvedIn (Rib.ofRoutes (M.states Y M.routers[i].index).main) z = true := by
    rw [idx h4 i, states_fin]
    exact resolved hmain (hY i).2 hcb hcnr hcov
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hkget xs hxs e he z himp hres
  have hyn : y.network = FatTree.dst :=
    (congrArg Prod.fst hyk).trans ((importRoute_network himp).1.trans
      ((exportRoute_network hexp).1.trans hbsn))
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (M.states Y M.routers[i].index).main)
      (M.states Y M.routers[i].index).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb
  have hinv := inv_step h2 h3 h4 hY hst
  have hbU := keeps_mem hinv.1 hb (hbn.trans hyn)
  obtain ⟨hbase, hnr, hpr⟩ := c6_at h6 hio
  have hbnr : b.nonRouting = false := by simpa using inU_mem hnr hbU (hbn.trans hyn)
  have hcblk : M.blockRouterCheck blk U (fun _ _ => #[]) M.routers[i] = true := by
    unfold c3 at h3; simp only [Array.all_eq_true'] at h3; exact h3 _ hmem
  obtain ⟨others, hoth, hm⟩ := step_main_block (U := U) (menu := fun _ _ => #[]) hst hcblk hbase
    (states_inv hY _).1 (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  rw [hp] at hm

  have hex : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  dsimp only at hm
  rw [hex] at hm
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn.trans hyn, hbnr⟩
  have hy2b : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib_nonRouting hy2).1 with h | h
    · exact absurd (show blk y2.network = true by simp [blk, hy2n]) (hoth y2 h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨y2, hy2b, hy2n, ?_, inU_mem hpr (keeps_mem hinv.1 hy2b hy2n) hy2n⟩
  unfold keepB
  rw [hm, isActive_mainRib hy2]
  simp

/-- **The origin is live after it updates**, once its main RIB was built by an update. -/
theorem live_origin (h1 : c1 M = true) (h2 : c2 M = true) (h3 : c3 M U = true)
    (h4 : c4 M = true) (h5 : c5 M = true) (h7 : c7 M U o = true) {i : Fin M.size}
    (hio : i.val = o) {Y : Fin M.size → RouterState} (hY : ∀ k, Inv M U k (Y k))
    (hmain : MainOK M i (Y i)) : Live M i (M.system.update i Y #[]) := by
  unfold c7 at h7
  rw [← hio, Array.getElem?_eq_getElem i.isLt] at h7
  simp only [Bool.and_eq_true] at h7
  obtain ⟨⟨⟨⟨hc0, horig⟩, hkeep⟩, hann⟩, hagg⟩ := h7
  obtain ⟨c0, hc0b, hc0p⟩ := Array.any_eq_true'.mp hc0
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc0p
  obtain ⟨hc0n, hc0nr⟩ := hc0p
  have hc0n' : c0.network = FatTree.dst := by simpa [blk] using hc0n
  obtain ⟨st, hst, hup⟩ := update_eq h1 i Y
  rw [hup]
  have hmem : M.routers[i] ∈ M.routers := Array.getElem_mem _
  obtain ⟨p, hp, _⟩ := bgp_of h5 _ hmem
  have hp' : (M.routers[i.val]'i.isLt).bgp = some p := hp
  rw [hp'] at hagg
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hold : M.states Y M.routers[i].index = Y i := by rw [idx h4 i, states_fin]
  obtain ⟨rs, hrs, hbase⟩ := hmain
  obtain ⟨y0, hy0, hy0n⟩ := mainRib_nonempty ⟨c0, hbase c0 hc0b, rfl, hc0nr⟩
  rw [← hrs] at hy0
  have hy0nr : y0.nonRouting = false := by
    rw [hrs] at hy0; exact (mem_mainRib_nonRouting hy0).2
  have hy0U : y0 ∈ U i.val := keeps_mem_main (hY i).1 hy0 (hy0n.trans hc0n')
  have ho := inU_mem horig hy0U (hy0n.trans hc0n')
  simp only [hy0nr, Bool.false_or] at ho
  unfold originB at ho
  rw [hp'] at ho
  obtain ⟨⟨name, mech⟩, hpol, ho⟩ := List.any_eq_true.mp ho
  dsimp only at ho
  split at ho
  case h_2 => cases ho
  rename_i pol hfind
  split at ho
  case h_2 => cases ho
  rename_i o' hred
  obtain ⟨y, hy, hyn⟩ := origin_cand hc hpol hfind (by rw [hold]; exact hy0) hred
  have hyd : y.network = FatTree.dst := hyn.trans ((redistribute_network hred).trans
    (hy0n.trans hc0n'))
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (M.states Y M.routers[i].index).main)
      (M.states Y M.routers[i].index).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb
  have hinv := inv_step h2 h3 h4 hY hst
  have hbU : b ∈ U i.val := keeps_mem hinv.1 hb (hbn.trans hyd)
  have hbp : protoB b = true :=
    cand_proto (block := blk) hc hann hagg hbc (by simp [blk, hbn.trans hyd])
  have hk := inU_mem hkeep hbU (hbn.trans hyd)
  simp only [hbp, Bool.not_true, Bool.false_or] at hk
  refine ⟨b, hb, hbn.trans hyd, ?_, hbp⟩
  unfold keepB; simp only [Bool.or_eq_true]; exact Or.inl hk

theorem vf_sound {i : Fin M.size} {r : Route} (h : vfB M i r = true) : FatTree.ValleyFree M i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    refine ⟨l, hl, ?_⟩
    unfold upThenDownB at h
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩
  · cases h

/-- **The theorem, for any network that passes the checks.** -/
theorem valley_free_of_checks (h : allChecks M U o d f = true) :
    M.system.EventuallyStable (FatTree.Quiet M) M.init (FatTree.ValleyFree.Requirement M) := by
  intro ψ hf env henv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := checks h
  have henv' : ∀ t i, env t i = #[] := henv
  have hInv : ∀ t k, Inv M U k (M.system.run ψ env M.init t k) :=
    M.system.run_invariant_adm (FatTree.Quiet M) (Inv M U) M.init
      (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩)
      (fun i Y x hx hY => by
        obtain ⟨st, hst, hup⟩ := update_eq h1 i Y
        have hx' : x = #[] := hx
        rw [hx', hup]
        exact inv_step h2 h3 h4 hY hst) ψ env henv
  have hMain : ∀ i, M.system.EA ψ env M.init i (MainOK M i) := fun i =>
    M.system.ea_of_update hf (Inv M U) hInv i [] (by simp) _ (fun Y t _ _ => by
      rw [henv' t i]
      obtain ⟨st, hst, hup⟩ := update_eq h1 i Y
      rw [hup]
      exact mainOK_step hst)
  have hLive : ∀ n, ∀ i : Fin M.size, d i.val = n → M.system.EA ψ env M.init i (Live M i) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i hdi
      by_cases hio : i.val = o
      · exact M.system.ea_of_update hf (Inv M U) hInv i [(i, MainOK M i)]
          (by simpa using hMain i) _ (fun Y t hY hr => by
            rw [henv' t i]
            exact live_origin h1 h2 h3 h4 h5 h7 hio hY (hr (i, MainOK M i) (by simp)))
      · have h8i := h8
        unfold c8 at h8i
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h8i
        have h8i := (h8i i (List.mem_finRange i)).resolve_left hio
        split at h8i
        case h_2 => cases h8i
        rename_i l hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h8i
        obtain ⟨hlt, hpass⟩ := h8i
        have hlm : l ∈ M.routers[i].bgpLinks := Array.mem_of_getElem? hl
        have hs : l.sender < M.size := by
          unfold linkPass at hpass
          simp only [Bool.and_eq_true] at hpass
          have hp2 := hpass.2
          split at hp2
          · rename_i k hk
            exact (Array.getElem?_eq_some_iff.mp hk).1
          · cases hp2
        have hsrc := ih (d l.sender) (hdi ▸ hlt) ⟨l.sender, hs⟩ rfl
        exact M.system.ea_of_update hf (Inv M U) hInv i
          [(⟨l.sender, hs⟩, Live M ⟨l.sender, hs⟩), (i, MainOK M i)]
          (by simpa using ⟨hsrc, hMain i⟩) _ (fun Y t hY hr => by
            rw [henv' t i]
            exact live_fed h1 h2 h3 h4 h5 h6 hio hlm hpass hs hY
              (hr (⟨l.sender, hs⟩, Live M ⟨l.sender, hs⟩) (by simp))
              (hr (i, MainOK M i) (by simp)))
  obtain ⟨T, hT⟩ := M.system.ea_all (fun i => Live M i) (fun i => hLive _ i rfl)
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, hrn, _⟩ := hT t ht i
    exact ⟨r, hr, hrn⟩
  · intro r ⟨hr, hrn⟩
    have hrU := keeps_mem (hInv t i).1 hr hrn
    unfold c9 at h9
    simp only [List.all_eq_true] at h9
    exact vf_sound (inU_mem (h9 i (List.mem_finRange i)) hrU hrn)

end

end FatTree.Guarded.K20.Sol
