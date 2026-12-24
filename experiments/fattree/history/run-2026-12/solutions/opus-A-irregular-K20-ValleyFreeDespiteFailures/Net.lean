import experiments.fattree.spec.Spec
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Framework

/-!
# The argument for any network, from checks computed on it

`routerCheck N U e00 i` checks router `i`: the block of the destination stays in `U i`
(`blockRouterCheck`), the routes of `U i` are valley-free, and what the liveness argument needs.
`chainOK N U k i`: router `i` imports from `k` every route for the destination `k` may advertise.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

abbrev blk (q : Prefix) : Bool := q == FatTree.dst

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Valley-free routes, by computation -/

def pairLe : List Nat → Bool
  | [] => true
  | a :: t => t.all (a ≤ ·) && pairLe t

def pairGe : List Nat → Bool
  | [] => true
  | a :: t => t.all (a ≥ ·) && pairGe t

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k => pairLe (l.take k) && pairGe (l.drop k)

theorem pairLe_sound : ∀ l, pairLe l = true → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    simp only [pairLe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (pairLe_sound t h.2)

theorem pairGe_sound : ∀ l, pairGe l = true → l.Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    simp only [pairGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (pairGe_sound t h.2)

theorem upThenDownB_sound {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨_, _, (List.take_append_drop k l).symm, pairLe_sound _ h1, pairGe_sound _ h2⟩

section
variable (N : Network) (U : Nat → Array Route)

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upThenDownB l
  | none => false

theorem vfB_sound {i : Fin N.size} {r : Route} (h : vfB N i r = true) : FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDownB_sound h⟩
  · cases h

/-! ## Sessions that carry the destination -/

/-- Every route for the destination that router `l.sender` may advertise (other than its
connected routes), sent over `l` to router `i`, is imported, with a next hop that resolves. -/
def echeck (i : Nat) (l : BgpLink) : Bool :=
  match N.routers[i]?, N.routers[l.sender]? with
  | some r, some k => (U l.sender).all fun x => !(blk x.network) || (goodBase k).contains x ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some y) => match Bgp.importRoute r.config l.session y with
        | .ok (some z) => blk z.network && resolvesB r z
        | _ => false
      | _ => false
  | _, _ => false

/-- Router `i` learns the destination from router `k`. -/
def chainOK (k i : Nat) : Bool :=
  match N.routers[i]? with
  | some r => r.bgpLinks.any fun l => l.sender == k && echeck N U i l
  | none => false

theorem chainOK_sound {k i : Nat} (h : chainOK N U k i = true) :
    ∃ r, N.routers[i]? = some r ∧ ∃ l ∈ r.bgpLinks, l.sender = k ∧ ∃ rk, N.routers[k]? = some rk ∧
      ∀ x ∈ U k, x.network = FatTree.dst → x ∉ goodBase rk → ∃ y z,
        Bgp.exportRoute rk.config l.session.reverse x = .ok (some y) ∧
        Bgp.importRoute r.config l.session y = .ok (some z) ∧ z.network = FatTree.dst ∧
        resolvesB r z = true := by
  unfold chainOK at h
  split at h
  · rename_i r hr
    simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨j, hj, hs, he⟩ := h
    refine ⟨r, hr, _, Array.getElem_mem hj, hs, ?_⟩
    unfold echeck at he
    rw [hr] at he
    cases hrk : N.routers[r.bgpLinks[j].sender]? with
    | none => rw [hrk] at he; cases he
    | some rk =>
      rw [hrk] at he
      refine ⟨rk, hs ▸ hrk, fun x hx hxd hxg => ?_⟩
      simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at he
      rw [hs] at he
      rcases he x hx with (h1 | h1) | h1
      · simp [hxd] at h1
      · exact absurd (Array.contains_iff_mem.mp h1) hxg
      · split at h1
        · rename_i y hy
          split at h1
          · rename_i z hz
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact ⟨y, z, hy, hz, h1.1, h1.2⟩
          · cases h1
        · cases h1
  · cases h

/-! ## Checks on every router -/

def origB (r : Router) (c0 : Route) : Bool :=
  blk c0.network && match r.bgp with
    | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech c0 with
        | .ok (some y) => blk y.network
        | _ => false
      | none => false
    | none => false

def keepCheck (e00 : Nat) (i : Nat) (r : Router) : Bool :=
  if i == e00 then
    r.config.exportBgpFromBgpRib && r.config.keepsAdmin &&
    r.announcements.all (outsideB blk ·.network) &&
    (match r.bgp with | some p => p.aggregates.all (outsideB blk ·.network) | none => false) &&
    r.bgpLinks.all (fun l => Bgp.adminCost l.session.localEnd.process (learnedProto l.session) != 0) &&
    (U i).all (fun x => !(blk x.network) || (goodBase r).contains x ||
      x.bgp.map (·.receivedFrom) == some .self) &&
    (goodBase r).any (origB r)
  else
    r.base.all (outsideB blk ·.network) &&
    (U i).all (fun x => !(blk x.network) || !x.nonRouting)

def routerCheck (e00 : Nat) (i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r =>
    r.index == i &&
    N.blockRouterCheck blk U menu r &&
    (match r.bgp with
      | some p => !(Bgp.ribSettings p).multipath
      | none => false) &&
    r.bgpLinks.all (fun l => l.sender != i && !l.session.reverse.additionalPaths) &&
    keepCheck U e00 i r &&
    (if h : i < N.size then (U i).all (fun x => !(blk x.network) || vfB N ⟨i, h⟩ x) else false)

structure RC (e00 : Nat) (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  block : N.blockRouterCheck blk U menu N.routers[i] = true
  bgp : ∃ p, N.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false
  keep : keepCheck U e00 i N.routers[i] = true
  vf : ∀ x ∈ U i, blk x.network = true → vfB N i x = true

theorem rc_of {e00 : Nat} {i : Fin N.size} (h : routerCheck N U e00 i = true) : RC N U e00 i := by
  unfold routerCheck at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simp only [Bool.and_eq_true, beq_iff_eq, i.isLt, dite_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, h5, ?_⟩
  · split at h3
    · rename_i p hp; exact ⟨p, hp, by simpa using h3⟩
    · cases h3
  · intro l hl
    simp only [Array.all_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h4
    exact h4 l hl
  · intro x hx hb
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h6
    rcases h6 x hx with h | h
    · rw [hb] at h; cases h
    · exact h

/-! ## The invariant -/

def Inv (i : Fin N.size) (st : RouterState) : Prop := KeepsBlock blk (U i.val) st

theorem states_eq (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  unfold Network.states; simp [i.isLt]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ j, Inv N U j (Y j)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

variable {N U}

theorem update_eq (hsc : N.stepCheck = true) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N hsc i Y #[] (by simp)

theorem inv_update {e00 : Nat} (hsc : N.stepCheck = true) {i : Fin N.size} (hrc : RC N U e00 i)
    (Y : Fin N.size → RouterState) (hY : ∀ j, Inv N U j (Y j)) :
    Inv N U i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq hsc i Y
  rw [heq]
  have := step_block hst hrc.block (by rw [hrc.index]; exact states_keeps N U hY _) (by simp)
    (fun l _ => states_keeps N U hY _) (fun l _ => states_keeps N U hY _)
    (fun l _ => states_keeps N U hY _)
  rw [hrc.index] at this
  exact this

theorem base_update (hsc : N.stepCheck = true) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Base N.routers[i] (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq hsc i Y
  rw [heq]
  exact base_of_step hst

theorem act_e00 {e00 : Fin N.size} (hsc : N.stepCheck = true) (hrc : RC N U e00 e00)
    (Y : Fin N.size → RouterState) (hY : ∀ j, Inv N U j (Y j)) (hb : Base N.routers[e00] (Y e00)) :
    Act FatTree.dst N.routers[e00] (N.system.update e00 Y #[]) := by
  have hinv := inv_update hsc hrc Y hY
  obtain ⟨st, hst, heq⟩ := update_eq hsc e00 Y
  rw [heq] at hinv ⊢
  have hk := hrc.keep
  unfold keepCheck at hk
  simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨hexp, hadm⟩, hann⟩, hagg⟩, hlinks⟩, hU⟩, horig⟩ := hk
  obtain ⟨p, hp, _⟩ := hrc.bgp
  rw [hp] at hagg
  simp only [Array.any_eq_true] at horig
  obtain ⟨j, hj, ho⟩ := horig
  have hc0 := Array.getElem_mem hj
  generalize (goodBase N.routers[e00])[j] = c0 at ho hc0
  unfold origB at ho
  rw [hp] at ho
  simp only [Bool.and_eq_true, List.any_eq_true] at ho
  obtain ⟨_, ⟨name, mech⟩, hnm, ho⟩ := ho
  split at ho
  · rename_i pol hpol
    split at ho
    · rename_i y hy
      have hold : c0 ∈ (N.states Y N.routers[e00].index).main := by
        rw [hrc.index, states_eq]; exact hb.2 c0 hc0
      obtain ⟨b, hbm, hbn⟩ := originate hst hp hold hnm hpol hy
      obtain ⟨cands, hc, _, hbest⟩ := bgpBest_eq hst hp
      have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hbm))
      have hbd : blk b.network = true := by rw [hbn]; exact ho
      have hng := cand_not_good hc hann hagg hadm (fun l hl => by
        simp only [Array.all_eq_true', bne_iff_ne, ne_eq] at hlinks
        exact hlinks l hl) hbc hbd
      refine ⟨b, hbm, by simpa using hbd, hng, ?_⟩
      have hbU : b ∈ U e00 := hinv.1 b (by simp [hbm]) hbd
      simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hU
      rcases hU b hbU with (h | h) | h
      · rw [hbd] at h; cases h
      · exact absurd (Array.contains_iff_mem.mp h) hng
      · unfold keepB; rw [hexp]; simp at h; simp [h]
    · cases ho
  · cases ho

theorem act_step {e00 : Nat} (hsc : N.stepCheck = true) {i k : Fin N.size}
    (hrc : RC N U e00 i) (hrck : RC N U e00 k) (hne : i.val ≠ e00) (hch : chainOK N U k i = true)
    (Y : Fin N.size → RouterState) (hY : ∀ j, Inv N U j (Y j)) (hb : Base N.routers[i] (Y i))
    (ha : Act FatTree.dst N.routers[k] (Y k)) :
    Act FatTree.dst N.routers[i] (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq hsc i Y
  rw [heq]
  obtain ⟨r, hr, l, hl, hls, rk, hrk, hprop⟩ := chainOK_sound N U hch
  rw [Array.getElem?_eq_getElem i.isLt] at hr
  cases hr
  rw [Array.getElem?_eq_getElem k.isLt] at hrk
  cases hrk
  obtain ⟨b, hbm, hbn, hbg, hbk⟩ := ha
  have hbU : b ∈ U k := (hY k).1 b (by simp [hbm]) (by simp [hbn])
  obtain ⟨y, z, hy, hz, hzn, hres⟩ := hprop b hbU hbn hbg
  obtain ⟨p, hp, hmp⟩ := hrc.bgp
  obtain ⟨pk, hpk, _⟩ := hrck.bgp
  have hsend : N.states Y l.sender = Y k := by rw [hls]; exact states_eq N Y k
  have hk' : N.routers[l.sender]? = some N.routers[k] := by
    rw [hls]; exact Array.getElem?_eq_getElem k.isLt
  have hbase : Base N.routers[i] (N.states Y N.routers[i].index) := by
    rw [hrc.index, states_eq]; exact hb
  obtain ⟨b', hb', hb'n⟩ := receive hst hp hl hk' hpk (hrc.links l hl).2 hbase
    (hsend ▸ hbm) (hsend ▸ hbk) hy hz hres
  have hk := hrc.keep
  unfold keepCheck at hk
  have hne' : (i.val == e00) = false := by simpa using hne
  simp only [hne', Bool.false_eq_true, ite_false, Bool.and_eq_true] at hk
  obtain ⟨hbo, hnr⟩ := hk
  have hbd : blk b'.network = true := by rw [hb'n, hzn]; simp
  refine ⟨b', hb', hb'n.trans hzn, ?_, ?_⟩
  · intro hg
    have := (mem_goodBase hg).1
    simp only [Array.all_eq_true'] at hbo
    exact outside_of_outsideB (hbo b' this) hbd
  · unfold keepB
    have := active_after hst hrc.block hbo hp hmp
      (by rw [hrc.index]; exact states_keeps N U hY _)
      (fun l _ => states_keeps N U hY _) (fun l _ => states_keeps N U hY _)
      (fun l _ => states_keeps N U hY _)
      (by
        rw [hrc.index]
        intro x hx hxb
        simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hnr
        rcases hnr x hx with h | h
        · rw [hxb] at h; cases h
        · exact h) hb' hbd
    simp [this]

end

end FatTree.Sol

namespace FatTree.Sol

/-- Router `i` of `N`. -/
abbrev rt (N : LeanBatfish.Model.Network) (i : Fin N.size) : LeanBatfish.Model.Router := N.routers[i]

end FatTree.Sol
