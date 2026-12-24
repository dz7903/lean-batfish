import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of `FatTree.Guarded.K12` for the destination
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy LeanBatfish.Theory

attribute [local irreducible] network e00

/-! ## Reading the checks -/

/-- Router `v`. -/
abbrev R (v : Fin n) : Router := network.routers[v.val]'(by exact v.isLt)

theorem routerB_of (v : Fin n) : routerB v.val = true := by
  have h := routers_ok
  rw [List.all_eq_true] at h
  exact h v.val (List.mem_range.mpr (size_eq ▸ v.isLt))

theorem getD_fin (v : Fin n) : network.routers.getD v.val default = R v := by
  simp [Array.getD, v.isLt]

theorem routerB_parts (v : Fin n) :
    (R v).index = v.val ∧
    network.blockRouterCheck blk UU menu (R v) = true ∧
    fwdRouterB (R v) = true ∧
    (R v).config.keepsAdmin = true ∧
    (R v).announcements = #[] ∧
    (R v).externalPeers = #[] ∧
    (∃ p, (R v).bgp = some p ∧ p.aggregates = #[]) ∧
    (∀ l ∈ (R v).bgpLinks, linkB v.val l = true) ∧
    connB v.val = true := by
  have h := routerB_of v
  simp only [routerB, getD_fin, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff,
    Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9⟩
  revert h7
  cases (R v).bgp with
  | none => simp
  | some p => simp

/-! ## The invariant -/

/-- The invariant: the routes of the destination are among the computed ones, and every route
is usable for forwarding. -/
def Inv (v : Fin n) (x : RouterState) : Prop := KeepsBlock blk (UU v.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem states_inv {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (UU k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_fin (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

/-- An update succeeds and keeps the invariant. -/
theorem upd {v : Fin n} {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) :
    ∃ st, (R v).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st ∧ Inv v st := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  refine ⟨st, hst, heq, ?_⟩
  obtain ⟨hidx, hblock, hfwd, -⟩ := routerB_parts v
  refine ⟨?_, ?_⟩
  · have := step_block (menu := menu) hst hblock (states_inv hY _).1 (by simp)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    change KeepsBlock blk (UU (R v).index) st at this
    rwa [hidx] at this
  · exact step_fwd hst hfwd (fun k => (states_inv hY k).2) (by simp)


theorem linkB_parts {v : Nat} {l : BgpLink} (h : linkB v l = true) :
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
    l.session.reverse.advertiseInactive = true ∧ l.session.reverse.additionalPaths = false ∧
    l.sender ≠ v ∧ ∃ k, network.routers[l.sender]? = some k ∧ ∃ p, k.bgp = some p := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  revert h5
  cases network.routers[l.sender]? with
  | none => simp
  | some k => intro h5; exact ⟨k, rfl, Option.isSome_iff_exists.mp h5⟩

/-! ## The converged predicates -/

/-- `conn`: the main RIB resolves the next hops of the router's sessions and holds its own
routes for the destination; `sel`: the router selects a route for the destination. -/
def Q (v : Fin n) : Idx → RouterState → Prop
  | .conn, x => (∀ nh ∈ NH v.val, Bgp.resolvable (Rib.ofRoutes x.main) nh = true) ∧
      ∀ b ∈ MB v.val, b ∈ x.main
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ goodB r = true

theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

/-- After any update, `conn` holds. -/
theorem conn_of {v : Fin n} {Y : Fin n → RouterState} {st : RouterState}
    (hst : (R v).step network.routers (network.states Y) #[] = .ok st) (hinv : Inv v st) :
    Q v .conn st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hc := (routerB_parts v).2.2.2.2.2.2.2.2
  simp only [connB, getD_fin, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true',
    Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at hc
  obtain ⟨hnh, hmb⟩ := hc
  refine ⟨fun nh hnh' => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hb, hbnr, hbnet⟩ := hnh nh hnh'
    have key : ∀ rs : Array Route, b ∈ rs → Every Fwd (mainRib rs) →
        Bgp.resolvable (Rib.ofRoutes (mainRib rs)) nh = true := by
      intro rs hb hfw
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b, hb, rfl, hbnr⟩
      exact resolvable_mainRib hy (hfw y hy) b.network.len.isLt (by rw [hyn]; exact hbnet)
    have hfw := (AllFwd.tables hinv.2).1
    rw [hmain] at hfw ⊢
    exact key _ (by simp [hb]) hfw
  · obtain ⟨hbnr, hall⟩ := hmb b hb
    have hb' : b ∈ (R v).base ∧ blk b.network = true := by
      have := hb; simp only [MB, getD_fin] at this; exact Array.mem_filter.mp this
    have key : ∀ rs : Array Route, b ∈ rs → ∃ y ∈ mainRib rs, y.network = b.network ∧
        y.nonRouting = false := by
      intro rs hb
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b, hb, rfl, hbnr⟩
      exact ⟨y, hy, hyn, nonRouting_of_mainRib hy⟩
    obtain ⟨y, hym, hyn, hynr⟩ : ∃ y ∈ st.main, y.network = b.network ∧ y.nonRouting = false := by
      rw [hmain]; exact key _ (by simp [hb'.1])
    have hyU : y ∈ UU v.val := hinv.1.1 y (by simp [hym]) (by show blk y.network = true; rw [hyn]; exact hb'.2)
    rcases hall y hyU with (h | h) | h
    · simp [hyn] at h
    · rw [hynr] at h; cases h
    · exact h ▸ hym

theorem index_eq (v : Fin n) : (R v).index = v.val := (routerB_parts v).1

theorem old_eq (Y : Fin n → RouterState) (v : Fin n) : network.states Y (R v).index = Y v := by
  rw [index_eq, states_fin]

/-- After an update whose candidates include a route for the destination, `sel` holds. -/
theorem sel_of {v : Fin n} {Y : Fin n → RouterState} {st : RouterState}
    (hst : (R v).step network.routers (network.states Y) #[] = .ok st)
    (hc : ∀ p cands, (R v).bgp = some p →
      (R v).bgpCandidates network.routers p (network.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[]
        = .ok cands → ∃ c ∈ cands, c.network = FatTree.dst) :
    Q v .sel st := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [old_eq] at hbgp
  obtain ⟨-, -, -, hka, hann, hext, ⟨p, hp, hagg⟩, hlinks, -⟩ := routerB_parts v
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hc, hcn⟩ := hc p cands hp hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd heq
  refine ⟨b, hbest ▸ hb, hbn.trans hcn, ?_⟩
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hadm := bgpCandidates_admin hcands hka hann hagg (m := 1) (by simp [hext])
    (fun l hl => (linkB_parts (hlinks l hl)).1) b hbc
  unfold goodB
  cases hnr : b.nonRouting
  · simpa using hadm hnr
  · rfl

theorem fits_best {v : Fin n} {x : RouterState} (hx : Inv v x) {r : Route} (hr : r ∈ x.bgpBest)
    (hrn : r.network = FatTree.dst) : r ∈ UU v.val :=
  hx.1.1 r (by simp [hr]) (by show blk r.network = true; simp [blk, hrn])

/-- The root: `edge0_0` selects its own route for the destination. -/
theorem root_sel {Y : Fin n → RouterState} {st : RouterState}
    (hst : (R e00).step network.routers (network.states Y) #[] = .ok st)
    (hown : Q e00 .conn (Y e00)) : Q e00 .sel st := by
  refine sel_of hst fun p cands hp hcands => ?_
  have h := orig_ok
  unfold origB at h
  rw [getD_fin] at h
  dsimp only at h
  rw [hp] at h
  dsimp only at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨name, mech⟩, hmem, h⟩ := h
  simp only at h
  split at h
  · rename_i pol hpol
    rw [Array.any_eq_true'] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i y hy
      obtain ⟨c, hc, hcn⟩ := bgpCandidates_orig hcands hmem hpol (hown.2 x hx) hy
      exact ⟨c, hc, hcn.trans (by simpa using h)⟩
    · cases h
  · cases h


/-- A CB-edge: once `u` selects a route for the destination, `v` does after its update, when
the main RIB of `v` resolves the next hops of its sessions. -/
theorem edge_sel {u v : Fin n} (hok : edgeOkB u.val v.val = true) {Y : Fin n → RouterState}
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : (R v).step network.routers (network.states Y) #[] = .ok st)
    (hsrc : Q u .sel (Y u)) (hown : Q v .conn (Y v)) : Q v .sel st := by
  refine sel_of hst fun p cands hp hcands => ?_
  obtain ⟨r, hr, hrn, hgood⟩ := hsrc
  have hrU := fits_best (hY u) hr hrn
  unfold edgeOkB at hok
  split at hok
  · cases hok
  rename_i l hlink
  have hl : l ∈ (R v).bgpLinks := by
    unfold linkOf at hlink; rw [getD_fin] at hlink; exact Array.mem_of_find?_eq_some hlink
  have hlu : l.sender = u.val := by
    unfold linkOf at hlink
    have := Array.find?_some hlink
    simpa using this
  rw [Array.all_eq_true'] at hok
  have hpass := hok r hrU
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hpass
  rcases hpass with (h | h) | hpass
  · simp [blk, hrn] at h
  · rw [hgood] at h; cases h
  obtain ⟨-, hadv, hap, -, k, hk, pk, hpk⟩ := linkB_parts ((routerB_parts v).2.2.2.2.2.2.2.1 l hl)
  unfold passes at hpass
  rw [hk] at hpass
  dsimp only at hpass
  split at hpass
  case h_2 => cases hpass
  rename_i y hexp
  split at hpass
  case h_2 => cases hpass
  rename_i z himp
  rw [getD_fin] at himp
  simp only [Bool.and_eq_true, beq_iff_eq] at hpass
  obtain ⟨hzn, hzres⟩ := hpass
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hr' : r ∈ (network.states Y l.sender).bgpBest := by rw [hlu, states_fin]; exact hr
  have hyx := exports_mem_adv hxs hpk hap hadv hr' hexp
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    unfold resolvedB at hzres
    split
    · rename_i nh hnh
      rw [hnh] at hzres
      simp only at hzres
      simp [hown.1 nh (Array.contains_iff_mem.mp hzres)]
    · rfl
  obtain ⟨c, hc, hck⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs y hyx z himp hres
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hzn]

end FatTree.Guarded.K12.Sol
