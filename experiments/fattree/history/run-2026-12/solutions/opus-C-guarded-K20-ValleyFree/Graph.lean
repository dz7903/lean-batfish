import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.VF

/-!
# The converges-before graph

Converged predicates, for each router: `base` (its connected and local routes are in its main
RIB, which `mainRib` built) and `sel` (it selects a route for the destination that it sends to
its neighbors). CB-roots: every router reaches `base`, and `edge0_0` reaches `sel` from `base`.
CB-edges: along the links where the routes go (`delivers`), a router reaches `sel` from its
neighbor's `sel` and its own `base`.
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory Std.WP

attribute [local irreducible] snapshot network

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (h : k < network.size) :
    network.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-- An update of router `v` with no input is its step, which succeeds. -/
theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, (R v).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st := by
  obtain ⟨st, hst⟩ := step_ok (routerOk_of (rf v).ok) (network.states Y) (input := #[])
    (by simp)
  refine ⟨st, hst, ?_⟩
  show (R v).update network.routers (network.states Y) #[] = st
  unfold Router.update; rw [hst]

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (Pf v.val) x

theorem inv_step (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : (R v).step network.routers (network.states Y) #[] = .ok st) : Inv v st := by
  have hidx := (rf v).index
  have h := step_blockP (M := MenuF) hst (blockRouter v) ?_ ?_ ?_ ?_ ?_
  · rw [hidx] at h; exact h
  · rw [hidx, states_eq Y v.val v.isLt]; exact hY v
  · intro a ha; simp at ha
  · intro l hl; rw [(rf v).ospfLinks] at hl; simp at hl
  · intro l hl; rw [(rf v).isisLinks] at hl; simp at hl
  · intro l hl
    rw [states_eq Y l.sender (sender_lt hl)]
    exact hY _

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  simp only [FatTree.Quiet] at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  exact inv_step v Y hY hst

/-! ## Helpers about one update -/

/-- The main RIB keeps a routing route that no route for its prefix is preferred to. -/
theorem mem_mainRib_min {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A router sends, over a session without add-path, the export of each best path it keeps. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hkeep, ↓reduceIte, he, bind, Except.bind, pure, Except.pure, Option.map_some,
        Option.toArray_some]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The step of `localBest`. -/
def lbStep (p : BgpProcess) : Array Route → Route → Array Route := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) : localBest p rs = rs.foldl (lbStep p) #[] := rfl

/-- A step of `localBest` keeps a route for each network it had one for, and gets one for the
route it takes. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    (∀ n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ lbStep p acc r, y.network = n) ∧
      ∃ y ∈ lbStep p acc r, y.network = r.network := by
  simp only [lbStep]
  split
  · refine ⟨fun n ⟨y, hy, hn⟩ => ⟨y, Array.mem_push_of_mem _ hy, hn⟩, r, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · refine ⟨fun n ⟨y, hy, hn⟩ => ?_, r, ?_, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hij : i = j
        · subst hij
          exact ⟨r, by rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt,
            by rw [← hn, hp.1]⟩
        · refine ⟨acc[j], ?_, hn⟩
          rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, Array.getElem_setIfInBounds_ne hj hij⟩
      · rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
    · exact ⟨fun n h => h, acc[i], Array.getElem_mem hlt, hp.1⟩

/-- `localBest` keeps a route for each network of the routes it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  rw [localBest_eq, ← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize (#[] : Array Route) = init
  generalize rs.toList = l at hx ⊢
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with hxa | hx
    · subst hxa
      -- the witness for `x` survives the rest of the fold
      have keep : ∀ (l : List Route) (acc : Array Route) n, (∃ y ∈ acc, y.network = n) →
          ∃ y ∈ l.foldl (lbStep p) acc, y.network = n := by
        intro l
        induction l with
        | nil => intro acc n h; exact h
        | cons b bs ihb =>
          intro acc n h
          exact ihb _ n ((localBest_step p acc b).1 n h)
      exact keep as _ _ (localBest_step p init x).2
    · exact ih _ hx

/-! ## The converged predicates -/

/-- The indices of the converged predicates. -/
inductive Idx
  | base
  | sel
  deriving DecidableEq

/-- Router `v`'s main RIB was built by `mainRib` and holds its connected and local routes. -/
def QBase (v : Fin network.size) (x : RouterState) : Prop :=
  (∃ rs, x.main = mainRib rs) ∧ ∀ b ∈ (R v).base, b.admin = 0 → b.metric = 0 →
    b.nonRouting = false → b ∈ x.main

/-- The router selects a BGP route for the destination that it sends to its neighbors: its own,
or one active in its main RIB. -/
def QSel (x : RouterState) : Prop :=
  ∃ y ∈ x.bgpBest, y.network = FatTree.dst ∧ y.bgp.isSome = true ∧
    ((y.bgp.map (·.receivedFrom)) == some .self || (Rib.ofRoutes x.main).isActive y) = true

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .base => QBase v
  | .sel => QSel

theorem not_morePreferred_zero (y : Route) :
    Rib.morePreferred (Rib.mainPreference y) (0, 0) = false := by
  simp [Rib.morePreferred, Rib.mainPreference]

/-- Every update reaches `base`. -/
theorem root_base (v : Fin network.size) (Y : Fin network.size → RouterState) :
    QBase v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨⟨_, hmain⟩, fun b hb h0 hm hnr => ?_⟩
  rw [hmain]
  refine mem_mainRib_min ?_ hnr fun y _ _ _ => ?_
  · simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
  · simp [Rib.morePreferred, Rib.mainPreference, h0, hm]

theorem pb_attrs {ro : Role} {r : Route} (hro : ro ≠ .e00) (h : PB ro r) :
    r.bgp.isSome = true ∧ r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false := by
  cases ro
  case e00 => exact absurd rfl hro
  all_goals
    simp only [PB] at h
    obtain ⟨a, hb, _⟩ := h
    simp_all

theorem pb_of_pf {v : Nat} {r : Route} (hro : roleOf v ≠ .e00) (h : Pf v r) :
    PB (roleOf v) r := by
  unfold Pf at h
  revert h hro
  cases roleOf v <;> simp [PR]

theorem delivers_ne {s d : Role} (h : delivers s d = true) : d ≠ .e00 := by
  cases s <;> cases d <;> simp_all [delivers]

/-- The delivering condition of a link of router `v`. -/
def delSpec (r : Router) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := r.index, session := l.session,
    label := .del (roleOf l.sender) (roleOf r.index) }

/-- The router at the other end of link `l` of router `v`. -/
def senderOf {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) : Fin network.size :=
  ⟨l.sender, sender_lt hl⟩

/-- A router selects a route that it sends to its neighbors, `edge0_0` its own, the others one
active in their main RIBs. -/
theorem sel_of_step (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hro : roleOf v.val ≠ .e00) {st : RouterState}
    (hst : (R v).step network.routers (network.states Y) #[] = .ok st)
    {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = FatTree.dst) : QSel st := by
  have hidx := (rf v).index
  have hinv : Inv v st := inv_step v Y hY hst
  have hin : InBlock blk b := by simp [InBlock, blk, hbn]
  obtain ⟨hbs, hba, hbm, hbr⟩ := pb_attrs hro (pb_of_pf hro ((Every.ofKeepsP hinv).2.2.1 b hb hin))
  have hbase : (R v).base.all (outsideB blk ·.network) = true := by
    refine Array.all_eq_true'.mpr fun y hy => ?_
    have := (rf v).base y hy
    simp only [baseOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · simp [outsideB, h]
    · exact absurd ((rf v).role.mpr h.1.1.1.1.1.1) hro
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP (M := MenuF) hst (blockRouter v) hbase
    (by rw [hidx, states_eq Y v.val v.isLt]; exact hY v)
    (by intro l hl; rw [(rf v).ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [(rf v).isisLinks] at hl; simp at hl)
  obtain ⟨p, hp, _, hmp⟩ := (rf v).bgp
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain
  simp only [hexp] at hmain
  have hbm' : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
    refine mem_mainRib_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbr]⟩))
      hbr fun y hy hyn _ => ?_
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (by simp [InBlock, blk, hyn, hbn]) (hothers y hy)
    · have hy := (Array.mem_filter.mp hy).1
      have hyin : InBlock blk y := by simp [InBlock, blk, hyn, hbn]
      obtain ⟨_, hya, hym, _⟩ :=
        pb_attrs hro (pb_of_pf hro ((Every.ofKeepsP hinv).2.2.1 y hy hyin))
      simp [Rib.morePreferred, Rib.mainPreference, hya, hym, hba, hbm]
  refine ⟨b, hb, hbn, hbs, ?_⟩
  rw [hmain, isActive_mainRib hbm']
  simp

/-- **The CB-edges**: a router whose neighbor delivers it the destination selects a route once
the neighbor does and its own connected routes are in place. -/
theorem edge_sel (v : Fin network.size) (l : BgpLink) (hl : l ∈ (R v).bgpLinks)
    (hdel : delivers (roleOf l.sender) (roleOf v.val) = true)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hsrc : QSel (Y (senderOf hl))) (hown : QBase v (Y v)) :
    QSel (network.system.update v Y #[]) := by
  have hidx := (rf v).index
  have hlt := sender_lt hl
  obtain ⟨y, hy, hyn, hyb, hykeep⟩ := hsrc
  have hin : InBlock blk y := by simp [InBlock, blk, hyn]
  have hpr : Pf l.sender y := (Every.ofKeepsP (hY (senderOf hl))).2.2.1 y hy hin
  have hpb : PB (roleOf l.sender) y := by
    unfold Pf at hpr
    revert hpr
    cases roleOf l.sender
    case e00 =>
      intro hpr
      rcases hpr with hpn | h
      · simp [hpn.1] at hyb
      · exact h
    all_goals exact id
  -- The solver's condition: the link delivers a route, with the sender as next hop.
  have hdelvc := delOk _ (mem_linksOf hl (s := delSpec (R v) l)
    (by have hidx' : network.routers[v.val].index = v.val := hidx
        simp [linkSpecs, delSpec, hidx', hdel]))
  have ht := hdelvc y (fun p hp => by cases hp; exact hyn) hpb
  simp only [delTable, tableOf, xfer, Lbl.post, Lbl.err, delSpec] at ht
  obtain ⟨e, he, z, hz, hznh⟩ := through_of_triple ht
  -- The update.
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _, _⟩ := (rf v).bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some (R (senderOf hl)) := Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [states_eq Y l.sender hlt] at hxs'
  obtain ⟨pu, hpu, _, _⟩ := (rf (senderOf hl)).bgp
  have hap : l.session.reverse.additionalPaths = false := by
    have := (rf v).links l hl
    simp only [linkFacts, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.2
  have hcu : (R (senderOf hl)).config = configAt snapshot l.sender := (rf (senderOf hl)).cfg
  have hexpu : (R (senderOf hl)).config.exportBgpFromBgpRib = true := (rf (senderOf hl)).exp
  have he' : Bgp.exportRoute (R (senderOf hl)).config l.session.reverse y = .ok (some e) := by
    rw [hcu]; exact he
  have hemem : e ∈ xs := exports_mem_keep hxs' hpu hap hy (by
    simp only [Bool.or_eq_true] at hykeep ⊢
    rcases hykeep with h | h
    · left; left; right; simp only [Bool.and_eq_true]; exact ⟨hexpu, h⟩
    · right; exact h) he'
  have hz' : Bgp.importRoute (R v).config l.session e = .ok (some z) := by
    rw [(rf v).cfg, ← hidx]; exact hz
  -- The next hop resolves through the connected route of the link.
  have hres : resolvedIn (Rib.ofRoutes (network.states Y (R v).index).main) z = true := by
    rw [hidx, states_eq Y v.val v.isLt]
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    obtain ⟨⟨rs, hrs⟩, hbase⟩ := hown
    have := (rf v).links l hl
    simp only [linkFacts, Bool.and_eq_true] at this
    obtain ⟨i, hi, hb⟩ := Array.any_eq_true.mp this.2
    simp only [resolvesIn, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    obtain ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩ := hb
    have hbm := hbase _ (Array.getElem_mem hi) ha hm hnr
    rw [hrs] at hbm ⊢
    exact resolvable_mainRib hbm hnf (Fin.isLt _) hnet
  obtain ⟨c, hcc, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hemem z hz' hres
  have hcn : c.network = FatTree.dst := by
    have h1 : c.network = z.network := congrArg Prod.fst hck
    rw [h1, (Reasoning.importRoute_network hz').1, (Reasoning.exportRoute_network he').1, hyn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (R v).index).main)
    (old := (network.states Y (R v).index).bgp) hcc
  have hsel2 : st.bgpBest = _ := congrArg Prod.snd hsel
  rw [← hsel2] at hb
  exact sel_of_step v Y hY (delivers_ne hdel) hst hb (hbn.trans hcn)

/-- Redistribution at `edge0_0` gives routes of its BGP interface. -/
theorem origination_e00 : ∀ p, (R e00F).bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination (R e00F).config p →
    ∀ pol, name.bind (R e00F).config.routingPolicies.find? = some pol →
    ∀ x, Pf e00 x → InBlock blk x →
    FitsOptP blk (PB .e00) (Bgp.redistribute (R e00F).config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hin
  cases hb : x.isBgpRoute
  · obtain ⟨_, hpn⟩ := pn_of_pr hx hb
    rw [e00_facts.2.2 p hp] at hnm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some] at hpol
      rw [(rf e00F).cfg] at hpol ⊢
      have hnet : x.network = FatTree.dst := by simpa [InBlock, blk] using hin
      exact fitsOptP_of_triple (redist_e00 p pol hpol x hnet hpn.1 hpn.2.1 hpn.2.2)
    · simp at hpol
  · rw [redistribute_bgpRoute hb]
    intro y hy; cases hy

/-- **The CB-root of `edge0_0`**: once its connected routes are in place, it selects its own
route for the destination. -/
theorem root_sel (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hown : QBase e00F (Y e00F)) : QSel (network.system.update e00F Y #[]) := by
  have hidx : (R e00F).index = e00 := (rf e00F).index
  have hold : network.states Y (R e00F).index = Y e00F := by
    rw [hidx]; exact states_eq Y e00 e00F.isLt
  -- The connected route for the destination.
  obtain ⟨c0, hc0, hc0b⟩ := e00_facts.1
  have hbo := (rf e00F).base c0 hc0
  simp only [baseOk, hc0b, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hbo
  obtain ⟨⟨⟨⟨⟨⟨_, hcb⟩, hcg⟩, hcm⟩, hca⟩, hcnr⟩, hcp⟩ := hbo
  have hcmain : c0 ∈ (Y e00F).main := hown.2 c0 hc0 hca hcm hcnr
  have hcnet : c0.network = FatTree.dst := by simpa [blk] using hc0b
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp e00_facts.2.1
  -- The update.
  obtain ⟨st, hst, heq⟩ := update_eq e00F Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, hagg, _⟩ := (rf e00F).bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hexp := (rf e00F).exp
  have horig := e00_facts.2.2 p hp
  simp only [bgpOrigination, hexp, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at horig
  -- The redistributed route.
  have hpol' : (configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some pol := by rw [← hpol, (rf e00F).cfg]; rfl
  obtain ⟨o, ho, z, rfl, hzpb⟩ := of_triple_ok
    (redist_e00_del p pol hpol' c0 hcnet hcb hcg hcm hcp)
  have ho' : Bgp.redistribute (R e00F).config p pol .redistribute c0 = .ok (some z) := by
    rw [(rf e00F).cfg]; exact ho
  have hzn : z.network = FatTree.dst := (Reasoning.redistribute_network ho').trans hcnet
  -- It is a candidate.
  have hcands := hc
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horigd, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  simp only [pure, Except.pure, Except.ok.injEq] at hcands
  have hzo : z ∈ originated := by
    simp only [hexp, ↓reduceIte] at horigd
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)] := List.mem_cons_self
    obtain ⟨ws, hws⟩ := collect_each horigd hmem
    refine collect_mem horigd hmem hws ?_
    simp only [horig.1, Option.bind_some, hpol] at hws
    refine collect_mem hws (x := c0) (zs := #[z]) ?_ ?_ (by simp)
    · rw [hold]; exact Array.mem_toList_iff.mpr hcmain
    · have ho'' : Bgp.redistribute network.routers[e00F.val].config p pol .redistribute c0 =
          .ok (some z) := ho'
      simp [ho'']; rfl
  obtain ⟨y, hy, hyn⟩ := localBest_network p hzo
  obtain ⟨c, hcc, hck⟩ : ∃ c ∈ cands, sourceKey c = sourceKey y := by
    rw [← hcands]
    exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy))
  have hcn : c.network = FatTree.dst := by
    have h1 : c.network = y.network := congrArg Prod.fst hck
    rw [h1, hyn, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (R e00F).index).main)
    (old := (network.states Y (R e00F).index).bgp) hcc
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hsel2 : st.bgpBest = _ := congrArg Prod.snd hsel
  rw [← hsel2] at hb
  -- Every candidate is of `edge0_0`'s BGP interface.
  have hfits := bgpCandidates_fits (Q := PB .e00) (Pold := Pf e00) (Pk := Pf) (M := MenuF e00)
    hc (rf e00F).anns hagg (origination_e00 p hp) (by intro ip s hs; rw [(rf e00F).ext] at hs; simp at hs)
    (fun l hl k _ => by
      have := (rf e00F).links l hl
      simp only [linkFacts, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2)
    (fun l hl k _ => by
      have := (rf e00F).links l hl
      simp only [linkFacts, Bool.and_eq_true] at this
      exact this.1.2)
    (fun l hl k hk x hx hin => by
      have h := send_fits_pb e00F l hl k hk x hx hin
      rw [hidx, e00_role] at h
      exact h)
    (by rw [hold]; exact (Every.ofKeepsP (hY e00F)).1)
    (by intro a ha; simp at ha)
    (fun l hl => by
      rw [states_eq Y l.sender (sender_lt hl)]
      exact (Every.ofKeepsP (hY _)).1)
    (fun l hl => by
      rw [states_eq Y l.sender (sender_lt hl)]
      exact (Every.ofKeepsP (hY _)).2.2.1)
  have hbpb : PB .e00 b := hfits b hbc (by simp [InBlock, blk, hbn.trans hcn])
  obtain ⟨a, hba, _, _, _, _, hrf, _⟩ := hbpb
  refine ⟨b, hb, hbn.trans hcn, by simp [hba], ?_⟩
  simp [hba, hrf]

end FatTree.Guarded.K20.Sol
