import experiments.fattree.runs.trial.Inv

/-!
# The converges-before graph

Predicates of each router (`Idx`):

* `conn`: the remote address of each of its sessions resolves in its main RIB (a CB-root: the
  connected subnets are always there);
* `orig` (the origin `edge0_0` only): its connected route for the destination is in its main
  RIB (a CB-root);
* `rt`: it selects a route for the destination, which is active in its main RIB (at the origin:
  which is not the connected route). At the origin a CB-root with `orig` as own predicate; at
  every other router, CB-edges from the routers that send it the destination, with `conn` as
  own predicate.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Theory IndexedCBGraph

inductive Idx
  | conn
  | orig
  | rt
  deriving DecidableEq

/-- The converged predicates. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => ∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => c0 ∈ x.main
  | .rt, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧
      (if v.val = origin then r ≠ c0 else (Rib.ofRoutes x.main).isActive r = true)

/-! ## Roots -/

theorem conn_root (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ w, Inv w (Y w)) : Q v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  have hinv := inv_update v Y x hx hY
  rw [heq] at hinv ⊢
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  have hc := Array.all_eq_true'.mp (all_routers conn_ok v) l hl
  obtain ⟨c, hcb, hc'⟩ := Array.any_eq_true'.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc'
  obtain ⟨hnr, hnet⟩ := hc'
  have hf := hinv.2.tables.1
  rw [hmain] at hf ⊢
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hcb)))), rfl, hnr⟩
  exact resolvable_mainRib hy (hf y hy) (by decide) (hyn.trans hnet)

/-- The origin, `edge0_0`. -/
def o12 : Fin N.size := ⟨origin, origin_lt⟩

theorem origin_facts :
    c0 ∈ N.routers[o12].base ∧ c0.nonRouting = false ∧ c0.protocol = .connected ∧
    N.routers[o12].config.exportBgpFromBgpRib = true ∧ N.routers[o12].externalPeers.isEmpty ∧
    (N.routers[o12].base.all fun c => !blk c.network || c == c0) ∧
    ((U origin).all fun c => !blk c.network || c.nonRouting || c == c0) ∧
    (match N.routers[o12].bgp with
      | some p => (bgpOrigination N.routers[o12].config p).any fun (name, mech) =>
          match name.bind N.routers[o12].config.routingPolicies.find? with
          | some pol => match Bgp.redistribute N.routers[o12].config p pol mech c0 with
            | .ok (some _) => true
            | _ => false
          | none => false
      | none => false) = true := by
  have h := origin_ok
  rw [show origin = o12.val from rfl, getD_eq] at h
  exact h

/-- The parts of an update of a router without statics, generated routes, OSPF or IS-IS. -/
theorem step_main {v : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : N.routers[v].step N.routers X x = .ok st) :
    N.routers[v].bgpStep N.routers X (X N.routers[v].index)
        (Rib.ofRoutes (X N.routers[v].index).main) x = .ok (st.bgp, st.bgpBest) ∧
    st.main = mainRib (N.routers[v].base ++ #[] ++ #[] ++ #[] ++ #[] ++
      (match N.routers[v].bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) := by
  have hp := all_routers plain_ok v
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none] at hp
  obtain ⟨⟨⟨hcs, hgr⟩, hospf⟩, hisis⟩ := hp
  obtain ⟨ospfRes, isisRes, stat, gens, hos, his, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  refine ⟨hbgp, ?_⟩
  unfold Router.ospfStep at hos
  simp only [hospf, pure, Except.pure, Except.ok.injEq] at hos
  unfold Router.isisStep at his
  simp only [hisis, pure, Except.pure, Except.ok.injEq] at his
  unfold Router.activeStatics at hstat
  simp only [hcs, Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hstat
  unfold Router.generated at hgens
  simp only [hgr, Array.isEmpty_empty, ite_true, pure, Except.pure, Except.ok.injEq] at hgens
  subst hos his hstat hgens
  exact hmain

theorem orig_root (Y : Fin N.size → RouterState) (x : Input) (hx : Open N o12 x)
    (hY : ∀ w, Inv w (Y w)) : Q o12 .orig (N.system.update o12 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step o12 Y hx
  have hinv := inv_update o12 Y x hx hY
  rw [heq] at hinv ⊢
  obtain ⟨hc0, hnr, -, -, -, hbase, hU, -⟩ := origin_facts
  have hk := Every.ofKeeps hinv.1
  show c0 ∈ st.main
  rw [(step_main hst).2]
  refine mem_mainRib_of_only (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc0))))) hnr ?_
  intro y hy hyn hynr
  have hyb : blk y.network = true := by rw [hyn, c0_network]; simp [blk]
  simp only [Array.mem_append, Array.not_mem_empty, or_false] at hy
  rcases hy with hy | hy
  · have := Array.all_eq_true'.mp hbase y hy
    simp only [hyb, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    exact this
  · have hy := (Array.mem_filter.mp hy).1
    have hyU : y ∈ U origin := by
      split at hy
      · rcases mem_exposed hy with hy | hy
        · exact hk.2.1 y hy hyb
        · exact hk.2.2.1 y hy hyb
      · simp at hy
    have := Array.all_eq_true'.mp hU y hyU
    simp only [hyb, hynr, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    exact this


/-- The origin's candidates are never its connected route: they are BGP routes. -/
theorem origin_cand_ne {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {x : Input}
    {p : BgpProcess} (hp : N.routers[o12].bgp = some p) {cands : Array Route}
    (hc : N.routers[o12].bgpCandidates N.routers p X old oldMain x = .ok cands)
    {b : Route} (hb : b ∈ cands) : b ≠ c0 := by
  have hpc0 := origin_facts.2.2.1
  have hna := all_routers noAnn_ok o12
  rw [hp] at hna
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hna
  intro hbc
  subst hbc
  rcases bgpCandidates_from hc hb with ⟨_, _, _, _, h⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol h] at hpc0; cases hpc0
  · rw [hna.1] at ha; simp at ha
  · rcases importRoute_protocol h with h | h <;> rw [h] at hpc0 <;> cases hpc0
  · rcases importRoute_protocol h with h | h <;> rw [h] at hpc0 <;> cases hpc0
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys _ hy
    rw [hna.2] at ha; simp at ha

theorem sel_root (Y : Fin N.size → RouterState) (x : Input) (hx : Open N o12 x)
    (hY : ∀ w, Inv w (Y w)) (hown : c0 ∈ (Y o12).main) : Q o12 .rt (N.system.update o12 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step o12 Y hx
  rw [heq]
  have hbgp := (step_main hst).1
  have hred := origin_facts.2.2.2.2.2.2.2
  split at hred
  · rename_i p hp
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
    obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.any_eq_true.mp hred
    simp only [] at hpol
    split at hpol
    · rename_i pol hpol'
      split at hpol
      · rename_i b0 hb0
        have hown' : c0 ∈ (N.states Y N.routers[o12].index).main := by
          rw [states_index]; exact hown
        obtain ⟨y, hy, hyn⟩ := bgpCandidates_originated hc hnm hpol' hown' hb0
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (N.states Y N.routers[o12].index).main)
          (old := (N.states Y N.routers[o12].index).bgp) hy
        have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
            (Rib.ofRoutes (N.states Y N.routers[o12].index).main)
            (N.states Y N.routers[o12].index).bgp cands).2 := congrArg Prod.snd hsel
        refine ⟨b, hbest ▸ hb, ?_, ?_⟩
        · rw [hbn, hyn, redistribute_network hb0, c0_network]
        · rw [if_pos (show o12.val = origin from rfl)]
          exact origin_cand_ne hp hc (mem_selectBgp (Or.inr hb))
      · simp at hpol
    · simp at hpol
  · simp at hred


/-! ## Edges -/

theorem states_val (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  simp [Network.states, k.isLt]

theorem bgp_of (v : Fin N.size) : ∃ p, N.routers[v].bgp = some p ∧
    (Bgp.ribSettings p).multipath = false := by
  have h := all_routers multipath_ok v
  split at h
  · rename_i p hp
    exact ⟨p, hp, by simpa using h⟩
  · cases h

theorem rt_edge (k v : Fin N.size) (he : edgeB k.val v.val = true) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N v x) (hY : ∀ w, Inv w (Y w)) (hprem : Q k .rt (Y k))
    (hconn : Q v .conn (Y v)) : Q v .rt (N.system.update v Y x) := by
  -- The link and what its check says.
  unfold edgeB at he
  rw [getD_eq] at he
  obtain ⟨l, hl, hlk⟩ := Array.any_eq_true'.mp he
  simp only [Bool.and_eq_true, beq_iff_eq] at hlk
  obtain ⟨hsender, hok⟩ := hlk
  unfold linkOkB at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨hadd, hvo⟩, hall⟩ := hok
  obtain ⟨r, hr, hrn, hcond⟩ := hprem
  have hrU : r ∈ U k.val := (Every.ofKeeps (hY k).1).2.2.1 r hr (inBlock_iff.mpr hrn)
  rw [hsender] at hall
  have hrc := Array.all_eq_true'.mp hall r hrU
  have hrb : blk r.network = true := blk_iff.mpr hrn
  obtain ⟨pK, hpK, -⟩ := bgp_of k
  -- The sender exports `r`, and `v` imports it with a next hop on its link.
  have hsend : (k.val = origin → r.bgp.map (·.receivedFrom) = some .self) ∧
      sendOkB v.val l false r = true := by
    by_cases hko : k.val = origin
    · rw [if_pos hko] at hcond
      have hne : (r == c0) = false := by simpa using hcond
      simp only [hrb, hko, hne, Bool.not_true, Bool.false_or, beq_self_eq_true, Bool.and_false,
        bne_self_eq_false, Bool.true_and, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hrc
      exact ⟨fun _ => hrc.1, hrc.2⟩
    · have hko' : (k.val == origin) = false := by simpa using hko
      have hko'' : (k.val != origin) = true := by simpa using hko
      simp only [hrb, hko', hko'', Bool.not_true, Bool.false_or, Bool.false_and, Bool.true_or,
        Bool.true_and] at hrc
      exact ⟨fun h => absurd h hko, hrc⟩
  obtain ⟨hself, hs⟩ := hsend
  unfold sendOkB at hs
  simp only [hsender, getD_eq, Bool.false_eq_true, ite_false] at hs
  split at hs
  case h_2 => cases hs
  rename_i e he'
  split at hs
  case h_2 => cases hs
  rename_i z hz
  have hznh : z.nextHop = .ip l.session.remoteIp := by simpa using hs
  -- The update of `v`.
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  have hinv := inv_update v Y x hx hY
  rw [heq] at hinv ⊢
  obtain ⟨p, hp, hmp⟩ := bgp_of v
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp (step_main hst).1
  have hK : N.routers[l.sender]? = some N.routers[k] := by
    rw [hsender]; simp [k.isLt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hK
  rw [hsender, states_val] at hxs
  have hadd' : l.session.reverse.additionalPaths = false := by simpa using hadd
  have hexp : e ∈ xs := by
    by_cases hko : k.val = origin
    · have hcfg : N.routers[k].config.exportBgpFromBgpRib = true := by
        have := origin_facts.2.2.2.1
        have hk : k = o12 := Fin.ext hko
        rw [hk]; exact this
      exact exports_mem_self hxs hpK hadd' hcfg hr (hself hko) he'
    · rw [if_neg hko] at hcond
      exact exports_mem hxs hpK hadd' hr hcond he'
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, states_index]
    simp [hconn l hl]
  have hxs' : N.routers[k].exports (N.states Y l.sender) l.session.reverse = .ok xs := by
    rw [hsender, states_val]; exact hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hK xs hxs' e hexp z hz hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg (·.1) hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he').1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main)
      (N.states Y N.routers[v].index).bgp cands).2 := congrArg Prod.snd hsel
  rw [← hbest] at hb
  rw [hyn] at hbn
  -- `b` is a routing route, so the main RIB has a route for the destination, from the BGP RIB.
  have hvo' : v.val ≠ origin := by simpa using hvo
  have hoth := List.all_eq_true.mp others_ok v (List.mem_finRange v)
  have hvb : (v.val == origin) = false := by simpa using hvo'
  simp only [hvb, Bool.false_or, Bool.and_eq_true] at hoth
  obtain ⟨hUr, hbase⟩ := hoth
  have hbU : b ∈ U v.val := (Every.ofKeeps hinv.1).2.2.1 b hb (inBlock_iff.mpr hbn)
  have hbnr : b.nonRouting = false := by
    have := Array.all_eq_true'.mp hUr b hbU
    simpa [blk_iff.mpr hbn] using this
  obtain ⟨others, hout, hmain⟩ := step_main_block hst (all_routers blockCheck_ok v) hbase
    (by rw [states_index, index_eq]; exact (hY v).1) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _)
  have hexpd : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [hp, hexpd] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd (inBlock_iff.mpr hy'n) (hout y' h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨y', hy'b, hy'n, ?_⟩
  rw [if_neg hvo', hmain]
  exact isActive_mainRib hy'

end FatTree.Open.K4.Sol
