import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Block
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the fat tree with 4 pods under the policy `open`

Its invariant, converged predicates, roots and edges, and their verification conditions.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Reasoning

set_option linter.unusedSimpArgs false

/-! ## The checks, decided -/

theorem stepCheck_ok : N.stepCheck = true := by native_decide
theorem index_ok : indexB = true := by native_decide
theorem block_ok : blockB = true := by native_decide
theorem valley_ok : valleyB = true := by native_decide
theorem noSelf_ok : noSelfB = true := by native_decide
theorem bgp_ok : bgpB = true := by native_decide
theorem origin_ok : originB = true := by native_decide
theorem e00_ok : e00B = true := by native_decide
theorem chains_ok : chainsB = true := by native_decide

/-! ## Reading the checks -/

theorem index_eq (v : Fin N.size) : N.routers[v].index = v.val := by
  have := index_ok
  simp only [indexB, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at this
  exact this v

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states]

theorem getElem?_fin (v : Fin N.size) : N.routers[v.val]? = some N.routers[v] := by
  simp

theorem conns_eq (v : Fin N.size) :
    conns v.val = N.routers[v].base.filter fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting := by
  simp [conns]

theorem mem_conns {v : Fin N.size} {c : Route} (h : c ∈ conns v.val) :
    c ∈ N.routers[v].base ∧ c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false := by
  rw [conns_eq] at h
  have ⟨h1, h2⟩ := Array.mem_filter.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  exact ⟨h1, h2.1.1, h2.1.2, h2.2⟩

theorem blockCheck (v : Fin N.size) :
    N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[v] = true ∧
      ∀ e ∈ N.routers[v].externalPeers, importRejects N.routers[v].config e.2 dst = true := by
  have := block_ok
  simp only [blockB, Array.all_eq_true', Bool.and_eq_true] at this
  have h := this _ (Array.getElem_mem v.isLt)
  exact ⟨h.1, fun e he => h.2 e he⟩

theorem bgp_some (v : Fin N.size) :
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have := bgp_ok
  simp only [bgpB, Array.all_eq_true'] at this
  have h := this _ (Array.getElem_mem v.isLt)
  split at h
  · rename_i p hp
    exact ⟨p, hp, by simpa using h⟩
  · cases h

theorem blk_iff {n : Prefix} : blk n = true ↔ n = dst := by simp [blk]

/-! ## The invariant -/

def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem update_eq (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N stepCheck_ok v Y x fun a ha => by
    obtain ⟨_, _, _, _, _, h⟩ := hx a ha
    rw [h]; rfl

theorem rej (v : Fin N.size) : ∀ e ∈ N.routers[v].externalPeers, ∀ x y, InBlock blk x →
    Bgp.importRoute N.routers[v].config e.2 x = .ok (some y) → False := by
  intro e he x y hx hy
  exact importRoute_rejects ((blockCheck v).2 e he) (blk_iff.mp hx) hy

theorem step_inv {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) (hY : ∀ w, Inv w (Y w)) :
    Inv v st := by
  have := step_block_rej h (blockCheck v).1 (by rw [index_eq]; exact states_keeps hY _)
    (rej v) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _)
  rw [index_eq] at this
  exact this

theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (N.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq v Y x hx
  rw [heq]
  exact step_inv h hY

/-! ## The converged predicates -/

/-- A best path the router sends on: originated by itself (exported from its BGP RIB), or
active in its main RIB. -/
def keepB (v : Fin N.size) (x : RouterState) (r : Route) : Bool :=
  (N.routers[v].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive r

def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => (∃ rs, x.main = mainRib rs) ∧ ∀ c ∈ conns v.val, c ∈ x.main
  | .dst, x => ∃ r ∈ x.bgpBest, r.network = dst ∧ r ∉ conns v.val ∧ keepB v x r = true

/-! ## Connected routes -/

theorem step_conn {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) : Q v .conn st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨⟨_, hmain⟩, fun c hc => ?_⟩
  obtain ⟨hb, ha, hm, hnr⟩ := mem_conns hc
  rw [hmain]
  refine mem_mainRib_min ?_ hnr ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

theorem root_conn (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x) :
    Q v .conn (N.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq v Y x hx
  rw [heq]
  exact step_conn h

/-! ## Origination at edge0_0 -/

theorem okSome_eq {e : EvalM (Option Route)} {y : Route} (h : okSome e = some y) :
    e = .ok (some y) := by
  unfold okSome at h
  split at h
  · cases h; rfl
  · cases h

theorem mem_origFrom {r : Router} {p : BgpProcess} (hp : r.bgp = some p) {x y : Route} :
    y ∈ origFrom r x ↔ ∃ name mech pol, (name, mech) ∈ bgpOrigination r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      Bgp.redistribute r.config p pol mech x = .ok (some y) := by
  unfold origFrom
  rw [hp]
  simp only [Array.mem_flatMap, List.mem_toArray]
  constructor
  · rintro ⟨⟨name, mech⟩, hnm, hy⟩
    simp only [] at hy
    split at hy
    · rename_i pol hpol
      cases ho : okSome (Bgp.redistribute r.config p pol mech x) with
      | none => rw [ho] at hy; simp at hy
      | some y' =>
        rw [ho] at hy
        simp at hy
        subst hy
        exact ⟨name, mech, pol, hnm, hpol, okSome_eq ho⟩
    · simp at hy
  · rintro ⟨name, mech, pol, hnm, hpol, hy⟩
    refine ⟨(name, mech), hnm, ?_⟩
    simp only [hpol, hy, okSome]
    simp

theorem e00_router : N.routers[e00]? = some N.routers[e00F] := getElem?_fin e00F

theorem own_send {r : Route} (h : Own r) : (r.bgp.map (·.receivedFrom) == some .self) = true := by
  unfold Own at h; simp [h]

theorem root_dst (Y : Fin N.size → RouterState) (x : Input) (hx : Open N e00F x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q e00F .conn (Y e00F)) :
    Q e00F .dst (N.system.update e00F Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq e00F Y x hx
  rw [heq]
  have hInv := step_inv h hY
  obtain ⟨p, hp, _⟩ := bgp_some e00F
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  rw [index_eq, states_self] at hc hsel
  have hbb : bgpBlockB N blk U (fun _ _ => #[]) N.routers[e00F] = true := by
    have := (blockCheck e00F).1
    simp only [Network.blockRouterCheck, Bool.and_eq_true] at this
    exact this.2
  have hfit := bgpCandidates_block_rej hp hc hbb
    (by rw [index_eq]; exact hY e00F) (rej e00F) (fun l _ => states_keeps hY _)
  rw [index_eq] at hfit
  have hfitU : ∀ y ∈ cands, y.network = dst → y ∈ U e00 := fun y hy hn => hfit y hy (blk_iff.mpr hn)
  -- The checks at edge0_0.
  have he := e00_ok
  unfold e00B at he
  rw [e00_router] at he
  simp only [hp] at he
  simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at he
  obtain ⟨⟨⟨hexp, hconnOwn⟩, horigOwn⟩, hdomB⟩ := he
  -- An originated route reaches the candidates.
  have ho := origin_ok
  unfold originB at ho
  rw [e00_router] at ho
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨c, hc0, hcn, y, hy, hyn⟩ := ho
  obtain ⟨name, mech, pol, hnm, hpol, hyr⟩ := (mem_origFrom hp).mp hy
  have hcm : c ∈ (Y e00F).main := hown.2 c hc0
  obtain ⟨z, hz, z', hzk, hz'n, name', mech', pol', hnm', hpol', x', hx', hz'r⟩ :=
    bgpCandidates_orig hc hnm hpol hcm hyr
  have hx'n : x'.network = dst := by rw [← redistribute_network hz'r, hz'n, hyn]
  have hx'U : x' ∈ U e00 := (Every.ofKeeps (hY e00F)).1 x' hx' (blk_iff.mpr hx'n)
  have hOwnz' : Own z' := by
    have := horigOwn x' hx'U
    rcases this with h | h
    · rw [hx'n] at h; simp [blk] at h
    · exact h z' ((mem_origFrom hp).mpr ⟨name', mech', pol', hnm', hpol', hz'r⟩)
  have hzn : z.network = dst := by
    have := congrArg Prod.fst hzk; simp only [sourceKey] at this; rw [this, hz'n, hyn]
  have hOwnz : Own z := by
    have := congrArg (·.2.1) hzk; simp only [sourceKey] at this
    unfold Own; rw [this]; exact hOwnz'
  -- Own routes win.
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y e00F).main)
    (old := (Y e00F).bgp) (p := dst) (S := Own) ⟨z, hz, hzn, hOwnz⟩ (by
      intro c hc hcn hcS s hs hsn hsS igp arr
      have hcU := hfitU c hc hcn
      have hsU := hfitU s hs hsn
      have := hdomB c hcU
      rcases this with (h | h) | h
      · rw [hcn] at h; simp [blk] at h
      · exact absurd h hcS
      · have := h s hsU
        rcases this with (h' | h') | h'
        · rw [hsn] at h'; simp [blk] at h'
        · exact absurd hsS h'
        · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
          refine ⟨?_, ?_⟩
          · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s (by unfold hlocB at h3; intro hc; rw [hc] at h3; cases h3)
              (by omega)]; exact h1
          · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c (by unfold hlocB at h4; intro hc; rw [hc] at h4; cases h4)
              (by omega)]; exact h2)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00F).main) (old := (Y e00F).bgp) hz
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00F).main) (Y e00F).bgp cands).2 := by
    rw [← hsel]
  rw [hzn] at hbn
  have hOwnb := hdom b hb hbn
  refine ⟨b, hbest ▸ hb, hbn, fun hbc => hconnOwn b hbc hOwnb, ?_⟩
  unfold keepB
  simp [own_send hOwnb]
  exact Or.inl hexp

/-! ## Edges -/

theorem blk_dst : blk dst = true := by simp [blk]

theorem resolved_of {v : Fin N.size} {x : RouterState} (hown : Q v .conn x) {z : Route}
    (hz : resolvesB v z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨⟨rs, hrs⟩, hc⟩ := hown
  unfold resolvesB at hz
  unfold resolvedIn
  split at hz
  · rename_i nh hnh
    rw [hnh]
    simp only [Bool.or_eq_true, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hz ⊢
    rcases hz with hz | ⟨c, hcm, hf, hnet⟩
    · exact Or.inl hz
    · right
      have hcx := hc c hcm
      rw [hrs] at hcx ⊢
      exact resolvable_mainRib hcx hf c.network.len.isLt hnet
  · rename_i hnh
    split
    · rename_i nh' hnh'; exact absurd hnh' (hnh nh')
    · rfl

theorem edge_dst (v : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[v].bgpLinks)
    (hok : edgeOkB v l = true) (hact : activeB v = true) (hs : l.sender < N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q ⟨l.sender, hs⟩ .dst (Y ⟨l.sender, hs⟩)) (hown : Q v .conn (Y v)) :
    Q v .dst (N.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq v Y x hx
  rw [heq]
  have hInv := step_inv h hY
  obtain ⟨p, hp, hmp⟩ := bgp_some v
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  rw [index_eq, states_self] at hc hsel
  let u : Fin N.size := ⟨l.sender, hs⟩
  have hk : N.routers[l.sender]? = some N.routers[u] := getElem?_fin u
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxu : N.states Y l.sender = Y u := states_self Y u
  have hxs' := hxs
  rw [hxu] at hxs'
  obtain ⟨r, hr, hrn, _, hkeep⟩ := hsrc
  have hrU : r ∈ U l.sender := (Every.ofKeeps (hY u)).2.2.1 r hr (blk_iff.mpr hrn)
  -- The check on the edge.
  unfold edgeOkB at hok
  rw [getElem?_fin v, hk] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hok
  obtain ⟨hap, hall⟩ := hok
  have hr' := hall r hrU
  rcases hr' with (hr' | hr') | hr'
  · rw [hrn] at hr'; simp [blk] at hr'
  · rename_i hrc; exact absurd (Array.contains_iff_mem.mp hr') hrc
  split at hr'
  · rename_i e he
    split at hr'
    · rename_i z hz
      obtain ⟨p', hp', _⟩ := bgp_some u
      have he' := exports_mem' hxs' hp' hap hr hkeep (okSome_eq he)
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e he' z (okSome_eq hz)
        (resolved_of hown hr')
      have hyn : y.network = dst := by
        have := congrArg Prod.fst hyk; simp only [sourceKey] at this
        rw [this, (importRoute_network (okSome_eq hz)).1, (exportRoute_network (okSome_eq he)).1, hrn]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
        rw [← hsel]
      rw [← hbest] at hb
      rw [hyn] at hbn
      have hbU : b ∈ U v := (Every.ofKeeps hInv).2.2.1 b hb (blk_iff.mpr hbn)
      -- Mode B at `v`.
      unfold activeB at hact
      rw [getElem?_fin v] at hact
      simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hact
      obtain ⟨hbase, hsame⟩ := hact
      have hbU' := hsame b hbU
      rcases hbU' with hbU' | ⟨hbnr, hkey⟩
      · rw [hbn] at hbU'; simp [blk] at hbU'
      refine ⟨b, hb, hbn, fun hbc => ?_, ?_⟩
      · have := outside_of_outsideB (hbase b (mem_conns hbc).1)
        rw [hbn] at this; exact this blk_dst
      · obtain ⟨others, hothers, hmain⟩ := step_main_block h (blockCheck v).1
          (Array.all_eq_true'.mpr hbase) (by rw [index_eq, states_self]; exact hY v)
          (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
        rw [hp] at hmain
        simp only [] at hmain
        rw [exposed_single hmp] at hmain
        have hbm : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
          refine mem_mainRib_sameKey ?_ hbnr ?_
          · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)
          · intro y hy hyn _
            rcases Array.mem_append.mp hy with hy | hy
            · exact absurd (blk_iff.mpr (hyn.trans hbn)) (hothers y hy)
            · have hy := (Array.mem_filter.mp hy).1
              have hyU : y ∈ U v := (Every.ofKeeps hInv).2.2.1 y hy (blk_iff.mpr (hyn.trans hbn))
              rcases hkey y hyU with h' | h'
              · rw [hyn, hbn] at h'; simp [blk] at h'
              · exact h'
        unfold keepB
        rw [hmain]
        simp [isActive_mainRib hbm]
    · cases hr'
  · cases hr'

/-! ## The CB-graph -/

theorem mem_cbEdges {e : Edge N.size Idx} (he : e ∈ cbEdges) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, edgeOkB v l = true ∧ activeB v = true ∧
      ∃ hs : l.sender < N.size,
        e = { src := ⟨l.sender, hs⟩, prem := .dst, dst := v, own := [.conn], concl := .dst } := by
  unfold cbEdges at he
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, he⟩ := he
  unfold edgeOf at he
  split at he
  · rename_i hs
    split at he
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      simp only [Option.some.injEq] at he
      exact ⟨v, l, hl, hok.1, hok.2, hs, he.symm⟩
    · cases he
  · cases he

theorem edge_ne' : ∀ e ∈ cbEdges, e.src ≠ e.dst := by
  intro e he
  obtain ⟨v, l, hl, _, _, hs, rfl⟩ := mem_cbEdges he
  have := noSelf_ok
  simp only [noSelfB, List.all_eq_true, List.mem_finRange, true_implies, Array.all_eq_true',
    bne_iff_ne, ne_eq] at this
  intro h
  exact this v l hl (congrArg Fin.val h)

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def G : SystemCBGraph N.system (Open N) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := cbRoots
  edges := cbEdges
  edge_ne := edge_ne'
  inv_empty _ := keepsBlock_empty
  inv_update := inv_update
  root_update := by
    intro r hr Y x hx hY hown
    simp only [cbRoots, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with rfl | ⟨v, rfl⟩
    · exact root_dst Y x hx hY (hown .conn (by simp))
    · exact root_conn v Y x hx
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨v, l, hl, hok, hact, hs, rfl⟩ := mem_cbEdges he
    exact edge_dst v l hl hok hact hs Y x hx hY hsrc (hown .conn (by simp))

/-! ## The requirement -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  unfold upThenDownB at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {i : Fin N.size} {r : Route} (h : vfB i r = true) : ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem requirement (Y : Fin N.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement N Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hmem : (i, Idx.dst) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true]
      exact ⟨i, by simpa [isEdgeB, IsEdge] using hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hr, hrn⟩ := hr
    have hrU : r ∈ U i := (Every.ofKeeps (hY i)).2.2.1 r hr (blk_iff.mpr hrn)
    have := valley_ok
    simp only [valleyB, List.all_eq_true, List.mem_finRange, true_implies, Array.all_eq_true',
      Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this i r hrU with h | h
    · rw [hrn] at h; simp [blk] at h
    · exact valleyFree_of h

/-! ## Failed links -/

theorem failed {F : List (Fin N.size × Fin N.size)} (hF : ∀ l ∈ F, Link N l.1 l.2) :
    ∀ x ∈ bothWays N F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  have hne : i ≠ j := by
    obtain ⟨l, hl, hs⟩ := hF _ hij
    have := noSelf_ok
    simp only [noSelfB, List.all_eq_true, List.mem_finRange, true_implies, Array.all_eq_true',
      bne_iff_ne, ne_eq] at this
    intro h
    exact this i l hl (by rw [hs, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

theorem certs : ∀ f ∈ targets, chainsOk G.roots G.edges 1 f.1 f.2 (cert f) = true := by
  have := chains_ok
  simp only [chainsB, List.all_eq_true] at this
  exact this

theorem main (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2)
    (hk : F.length ≤ 1) :
    N.system.EventuallyStableExcept (bothWays N F) (Open N) N.init
      (ValleyFreeDespiteFailures.Requirement N) :=
  G.eventuallyStable_chains (fun _ => keepsBlock_empty) targets 1 cert certs _
    (fun Y hY hQ => requirement Y hY hQ) (bothWays N F) F hk (failed hF)

end FatTree.Trial
