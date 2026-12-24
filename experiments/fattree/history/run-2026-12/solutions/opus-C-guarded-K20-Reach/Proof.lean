import experiments.fattree.runs.trial.Checks

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Smt
  LeanBatfish.Reasoning Std.WP

namespace FatTree.Guarded.K20.Sol

attribute [local irreducible] network snapshot e00cfg role

/-! ## Interfaces -/

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := PR (role i)

/-- No peer outside the network. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem PR_bgp {a : Nat} {r : Route} (ha : a ≠ 0) (h : PR a r) :
    r.generated = false ∧ r.nonRouting = false ∧ ∃ b, r.bgp = some b := by
  rcases a with _ | _ | _ | _ | a
  · exact absurd rfl ha
  all_goals
    simp only [PR] at h
    obtain ⟨h1, h2, b, hb⟩ := h
    refine ⟨h1, h2, b, ?_⟩
    first | exact hb | exact hb.1

theorem PR_isBgp {a : Nat} {r : Route} (ha : a ≠ 0) (h : PR a r) : r.isBgpRoute = true := by
  obtain ⟨hg, -, b, hb⟩ := PR_bgp ha h
  simp [Route.isBgpRoute, hb, hg]

theorem PLocal_isBgp {r : Route} (h : PLocal r) : r.isBgpRoute = true := by
  obtain ⟨hg, -, b, hb, -⟩ := h
  simp [Route.isBgpRoute, hb, hg]

theorem PSend_ne0 {a : Nat} (ha : a ≠ 0) (m : Bool) (r : Route) : PSend a m r = PR a r := by
  rcases a with _ | a
  · exact absurd rfl ha
  · cases m <;> rfl

theorem PIn_PR {b : Nat} {r : Route} (h : PIn b r) : PR b r := by
  rcases b with _ | b
  · exact Or.inr h
  · exact h

theorem cfg_eq {u : Nat} {k : Router} (hk : network.routers[u]? = some k) :
    (network.routers[u]!).config = k.config := by
  simp [getElem!_def, hk]

/-! ## Link conditions, from the tables -/

theorem fits_mem {v : Fin n} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) (m : Bool)
    (hm : m = true → role l.sender = 0) :
    ({ sender := l.sender, receiver := v, session := l.session, main := m
       label := (role l.sender, role v, m) } : LinkSpec (Nat × Nat × Bool)) ∈ fitsTable.links := by
  simp only [fitsTable, fitsLinks, List.mem_flatMap, List.mem_range]
  refine ⟨v, v.isLt, l, ?_, ?_⟩
  · rw [getElem!_pos network.routers v.val v.isLt]
    exact Array.mem_toList_iff.mpr hl
  · cases m
    · exact List.mem_cons_self
    · simp [hm rfl]

theorem fitsVc_at {v : Fin n} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) (m : Bool)
    (hm : m = true → role l.sender = 0) {k : Router} (hk : network.routers[l.sender]? = some k)
    (x : Route) (hx : x.network = FatTree.dst) (hpre : PSend (role l.sender) m x) :
    Triple (xfer m k.config network.routers[v].config l.session x) True
      (fun o => ∀ z, o = some z → PIn (role v) z) (fun _ => True) := by
  have h := fitsVc _ (fits_mem hl m hm) x (by simp [fitsTable, hx]) hpre
  simp only [fitsTable, cfg_eq hk] at h
  rwa [getElem!_pos network.routers v.val v.isLt] at h

/-- What a neighbor sends of its interface, imported, fits the receiver's. -/
theorem sendFits {v : Fin n} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (PIn (role v)) k l.session.reverse network.routers[v].config l.session x := by
  have hnet := inBlock_iff.mp hin
  by_cases h0 : role l.sender = 0
  · have hx' : PConn x ∨ PLocal x := by simpa [P, h0, PR] using hx
    refine sendFitsP_of_main rfl ?_ ?_
    · rcases hx' with hc | hl'
      · exact triple_bgp_none hc.2.1
      · exact fitsVc_at hl false (by simp) hk x hnet (by rw [h0]; exact hl')
    · intro hb
      rcases hx' with hc | hl'
      · exact ⟨hc.1, fitsVc_at hl true (fun _ => h0) hk x hnet (by rw [h0]; exact hc)⟩
      · rw [PLocal_isBgp hl'] at hb; cases hb
  · refine sendFitsP_of_bgp rfl (PR_isBgp h0 hx) ?_
    exact fitsVc_at hl false (by simp) hk x hnet (by rw [PSend_ne0 h0]; exact hx)


/-! ## Origination at `edge0_0` -/

theorem fitsOptP_none {Q : Route → Prop} : FitsOptP blk Q (.ok none) := by
  intro y hy; cases hy

set_option maxRecDepth 100000 in
theorem redistribute_e00 {v : Fin n} (h0 : role v = 0) {p : BgpProcess}
    (hp : network.routers[v].bgp = some p) {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) {pol : RoutingPolicy}
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol)
    {x : Route} (hx : PConn x) (hnet : x.network = FatTree.dst) :
    Triple (Bgp.redistribute network.routers[v].config p pol mech x) True
      (fun o => ∃ z, o = some z ∧ PLocal z) (fun _ => False) := by
  obtain ⟨⟨p', hp', hred, hind⟩, hcfg⟩ := e00_facts rfl ((facts v).e00 h0)
  have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
  rw [hpp] at hred hind
  have hrib := (facts v).fromRib
  simp only [bgpOrigination, hrib, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at hnm
  refine hnm.elim (fun h => ?_) (fun h => ?_)
  · rw [h.1, hred, hcfg] at hpol
    simp only [Option.bind_some] at hpol
    rw [h.2, hcfg]
    exact redistVc p pol hpol x hnet hx
  · rw [h.1, hind] at hpol
    simp at hpol

/-! ## The invariant -/

theorem blockRouter (v : Fin n) : BlockRouterP network blk P M network.routers[v] := by
  have F := facts v
  have hidx := F.index
  obtain ⟨p, hp, hmp, hagg⟩ := F.proc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy hin
    rw [hidx]
    have hb := F.base
    have hnet := inBlock_iff.mp hin
    unfold baseB at hb
    split at hb
    · rename_i h0
      simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Option.isNone_iff_eq_none, decide_eq_true_eq] at hb
      rcases hb.1 y hy with h | ⟨⟨hb', hg⟩, hc⟩
      · exact absurd hnet h
      · simp only [P, h0, PR]
        exact Or.inl ⟨by simpa using hg, hb', hc⟩
    · simp only [Array.all_eq_true', Bool.not_eq_true', decide_eq_false_iff_not] at hb
      exact absurd hnet (hb y hy)
  · rw [F.statics]; simp
  · rw [F.generated]; simp
  · rw [F.ospfLocal]; simp
  · rw [F.isisLocal1]; simp
  · rw [F.isisLocal2]; simp
  · unfold OspfOwnP; rw [F.ospf]; trivial
  · unfold IsisOwnP; rw [F.isis]; trivial
  · refine ⟨by rw [F.announcements]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      rw [hp] at hp'; cases hp'
      rw [hagg]; simp
    · intro p' hp' name mech hnm pol hpol x hx hin
      rw [hidx] at hx ⊢
      by_cases h0 : role v = 0
      · have hx' : PConn x ∨ PLocal x := by simpa [P, h0, PR] using hx
        rcases hx' with hc | hl
        · refine fitsOptP_of_triple (triple_weaken
            (redistribute_e00 h0 hp' hnm hpol hc (inBlock_iff.mp hin)) ?_)
          intro z hz
          simp only [P, h0, PR]
          exact Or.inr hz
        · rw [redistribute_bgp (PLocal_isBgp hl)]; exact fitsOptP_none
      · rw [redistribute_bgp (PR_isBgp h0 hx)]; exact fitsOptP_none
    · intro ip s hs
      rw [F.externalPeers] at hs; simp at hs
    · intro l hl k _
      have := F.links l hl
      simp only [linkB, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2
    · intro l hl k _
      have := F.links l hl
      simp only [linkB, Bool.and_eq_true, Array.isEmpty_iff] at this
      rw [this.1.2]; simp
    · intro l hl k hk x hx hin
      rw [hidx]
      exact (sendFits hl hk x hx hin).mono fun z hz => PIn_PR hz


/-- The invariant of router `v`: it keeps the destination within its interface, and its routes
are usable for forwarding. -/
def Inv (v : Fin n) (X : RouterState) : Prop := KeepsBlockP blk (P v) X ∧ AllFwd X

theorem inv_empty (v : Fin n) : Inv v {} :=
  ⟨keepsBlockP_empty, by simp [AllFwd, Every, RouterState.routes]⟩

theorem states_at (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  simp [Network.states]

theorem states_inv {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact ⟨keepsBlockP_empty, by simp [AllFwd, Every, RouterState.routes]⟩

/-- An update succeeds and keeps the invariant. -/
theorem step_inv (v : Fin n) {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st ∧ Inv v st := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  refine ⟨st, hst, hupd, ?_⟩
  have F := facts v
  have hidx := F.index
  constructor
  · have := step_blockP (P := P) (M := M) hst (blockRouter v)
      (by rw [hidx]; exact (states_inv hY v).1) (by simp)
      (by rw [F.ospfLinks]; simp) (by rw [F.isisLinks]; simp)
      (fun l _ => (states_inv hY l.sender).1)
    rwa [hidx] at this
  · exact step_fwd hst F.fwd (fun k => (states_inv hY k).2) (by simp)


/-! ## The converged predicates -/

/-- The addresses of the router's BGP neighbors resolve in its main RIB; at `edge0_0`, the main
RIB has the connected route to the destination. -/
def QConn (v : Fin n) (X : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (role v = 0 → ∃ x ∈ X.main, x.network = FatTree.dst ∧ PConn x)

/-- The router selects a route to the destination that it passes on: active in its main RIB,
or `edge0_0`'s local route. -/
def QRoute (v : Fin n) (X : RouterState) : Prop :=
  ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ PSend (role v) false r ∧
    ((Rib.ofRoutes X.main).isActive r = true ∨ role v = 0)

def Q (v : Fin n) (i : Nat) (X : RouterState) : Prop := if i = 0 then QConn v X else QRoute v X

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := mem_bestBy h
  simpa using (Array.mem_filter.mp this).2

theorem base_mem {r : Router} {a b c d e : Array Route} {x : Route} (hx : x ∈ r.base) :
    x ∈ r.base ++ a ++ b ++ c ++ d ++ e := by
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))

theorem conn_update (v : Fin n) {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) :
    QConn v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd, hinv⟩ := step_inv v hY
  rw [hupd]
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have F := facts v
  have hfwd := (AllFwd.tables hinv.2).1
  constructor
  · intro l hl
    have hlb := F.links l hl
    simp only [linkB, linkResolvesB, Bool.and_eq_true, Array.any_eq_true',
      Bool.not_eq_true', decide_eq_true_eq] at hlb
    obtain ⟨x, hx, hnr, hxn⟩ := hlb.2
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := x.network) ⟨x, base_mem hx, rfl, hnr⟩
    rw [← hmain] at hy
    have hf : y.nonForwarding = false := hfwd y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hf x.network.len.isLt (by rw [hyn, Fin.eta]; exact hxn)
  · intro h0
    have hb := F.base
    simp only [baseB, h0, ↓reduceIte, Bool.and_eq_true, Array.any_eq_true',
      decide_eq_true_eq, Bool.not_eq_true'] at hb
    obtain ⟨x, hx, hxn, hnr⟩ := hb.2
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := FatTree.dst) ⟨x, base_mem hx, hxn, hnr⟩
    rw [← hmain] at hy
    refine ⟨y, hy, hyn, ?_⟩
    have hfit := (Every.ofKeepsP hinv.1).1 y hy (inBlock_iff.mpr hyn)
    simp only [P, h0, PR] at hfit
    rcases hfit with h | h
    · exact h
    · rw [hmain] at hy
      have := mainRib_nonRouting hy
      rw [h.2.1] at this; cases this


/-! ## What an update selects -/

/-- The BGP RIB an update builds is the selection among the candidates. -/
theorem bgp_parts (v : Fin n) {Y : Fin n → RouterState} {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    ∃ p cands, network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨p, hp, -, -⟩ := (facts v).proc
  obtain ⟨-, -, -, -, -, -, hbgp, -⟩ := step_parts hst
  rw [(facts v).index, states_at] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hc, by rw [← heq]⟩

/-- A router other than `edge0_0` that selects a route to the destination has one that is
active in its main RIB. -/
theorem active_of (v : Fin n) (h0 : role v ≠ 0) {Y : Fin n → RouterState}
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    (hinv : Inv v st) {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = FatTree.dst) :
    QRoute v st := by
  have F := facts v
  obtain ⟨p, hp, hmp, -⟩ := F.proc
  have hbase : network.routers[v].base.all (outsideB blk ·.network) = true := by
    have := F.base
    simp only [baseB, h0, ↓reduceIte] at this
    simpa [outsideB, blk] using this
  obtain ⟨others, hout, hmain⟩ := step_main_blockP (M := M) hst (blockRouter v) hbase
    (by rw [F.index]; exact (states_inv hY v).1) (by rw [F.ospfLinks]; simp)
    (by rw [F.isisLinks]; simp)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain
  simp only [hexp] at hmain
  have hkeep := (Every.ofKeepsP hinv.1).2.2.1
  have hbP : PR (role v) b := hkeep b hb (inBlock_iff.mpr hbn)
  have hnr := (PR_bgp h0 hbP).2.1
  have hmem : b ∈ others ++ st.bgpBest.filter (fun x => !x.nonRouting) :=
    Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩)
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := FatTree.dst) ⟨b, hmem, hbn, hnr⟩
  have hy' := mem_mainRib hy
  rcases Array.mem_append.mp hy' with ho | hf
  · exact absurd (inBlock_iff.mpr hyn) (hout y ho)
  · have hyb := (Array.mem_filter.mp hf).1
    refine ⟨y, hyb, hyn, ?_, Or.inl ?_⟩
    · rw [PSend_ne0 h0]; exact hkeep y hyb (inBlock_iff.mpr hyn)
    · rw [hmain]; exact isActive_mainRib hy


theorem deliverB_ne {a b : Nat} (h : deliverB a b = true) : b ≠ 0 ∧ a < b := by
  rcases a with _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | _ | b <;>
    simp_all [deliverB]

theorem getElem?_router {u : Nat} (hu : u < n) :
    network.routers[u]? = some network.routers[u] := Array.getElem?_eq_getElem hu

/-- **A CB-edge**: once a neighbor selects a route to the destination that it passes on, and the
router's own main RIB resolves its neighbors' addresses, the router's update selects one. -/
theorem edge_step {v : Fin n} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hd : deliverB (role l.sender) (role v) = true) (hs : l.sender < n)
    {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w))
    (hprem : QRoute ⟨l.sender, hs⟩ (Y ⟨l.sender, hs⟩)) (hown : QConn v (Y v)) :
    QRoute v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd, hinv⟩ := step_inv v hY
  rw [hupd]
  obtain ⟨r, hr, hrn, hpre, hkeep⟩ := hprem
  have hmem : ({ sender := l.sender, receiver := v, session := l.session
                 label := (role l.sender, role v) } : LinkSpec (Nat × Nat)) ∈ deliverTable.links := by
    simp only [deliverTable, deliverLinks, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter]
    refine ⟨v, v.isLt, l, ⟨?_, hd⟩, rfl⟩
    rw [getElem!_pos network.routers v.val v.isLt]
    exact Array.mem_toList_iff.mpr hl
  have hk := getElem?_router hs
  have hvc := deliverVc _ hmem r (by simp [deliverTable, hrn]) hpre
  simp only [deliverTable, xfer, cfg_eq hk] at hvc
  rw [getElem!_pos network.routers v.val v.isLt] at hvc
  obtain ⟨e, he, z, hz, hznh⟩ := through_of_triple hvc
  obtain ⟨p, cands, hp, hc, hsel⟩ := bgp_parts v hst
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hstates : network.states Y l.sender = Y ⟨l.sender, hs⟩ := states_at Y ⟨l.sender, hs⟩
  have hxs0 := hxs
  rw [hstates] at hxs
  have Fk := facts ⟨l.sender, hs⟩
  obtain ⟨pk, hpk, -, -⟩ := Fk.proc
  have hap : l.session.reverse.additionalPaths = false := by
    have := (facts v).links l hl
    simp only [linkB, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.2
  have hkeepE : (network.routers[l.sender].config.exportBgpFromBgpRib = true ∧
      ∃ a, r.bgp = some a ∧ a.receivedFrom = .self) ∨
      (Rib.ofRoutes (Y ⟨l.sender, hs⟩).main).isActive r = true := by
    by_cases h0 : role l.sender = 0
    · refine Or.inl ⟨by simpa using Fk.fromRib, ?_⟩
      simp only [h0] at hpre
      obtain ⟨-, -, a, ha, -, hself, -⟩ := hpre
      exact ⟨a, ha, hself⟩
    · exact Or.inr (hkeep.resolve_right h0)
  have he' := FatTree.Sol.exports_mem_keep hxs (by simpa using hpk) hap hr hkeepE he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hown.1 l hl]
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 e he' z hz hres
  have hcn : c.network = FatTree.dst := by
    have h1 := congrArg Prod.fst hck
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hcm
  rw [← hsel] at hb
  exact active_of v (deliverB_ne hd).1 hY hst hinv hb (hbn.trans hcn)


/-- At `edge0_0`, every candidate route to the destination is a local route. -/
theorem cands_local {v : Fin n} (h0 : role v = 0) {Y : Fin n → RouterState}
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    Every (FitsP blk PLocal) cands := by
  have F := facts v
  refine bgpCandidates_fits (Pold := P v) (Pk := P) (M := fun _ _ => False) hc
    (by rw [F.announcements]; simp) ?_ ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY v).1).1
    (by simp) (fun l _ => (Every.ofKeepsP (states_inv hY l.sender).1).1)
    (fun l _ => (Every.ofKeepsP (states_inv hY l.sender).1).2.2.1)
  · exact (blockRouter v).bgp.aggregates p hp
  · intro name mech hnm pol hpol x hx hin
    have hx' : PConn x ∨ PLocal x := by simpa [P, h0, PR] using hx
    rcases hx' with hcn | hl
    · exact fitsOptP_of_triple (triple_weaken
        (redistribute_e00 h0 hp hnm hpol hcn (inBlock_iff.mp hin)) fun z hz => hz)
    · rw [redistribute_bgp (PLocal_isBgp hl)]; exact fitsOptP_none
  · intro ip s hs
    rw [F.externalPeers] at hs; simp at hs
  · exact (blockRouter v).bgp.addPaths
  · exact (blockRouter v).bgp.generated
  · intro l hl k hk x hx hin
    have := sendFits hl hk x hx hin
    simp only [h0] at this
    exact this


/-- At `edge0_0`, once its main RIB has the connected route, its update has a candidate route to
the destination: the redistributed one. -/
theorem cand_exists {v : Fin n} (h0 : role v = 0) {Y : Fin n → RouterState}
    (hown : QConn v (Y v)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    ∃ c ∈ cands, c.network = FatTree.dst := by
  obtain ⟨x0, hx0, hx0n, hx0c⟩ := hown.2 h0
  obtain ⟨⟨p', hp', hred, -⟩, hcfg⟩ := e00_facts rfl ((facts v).e00 h0)
  obtain ⟨-, -, pol, hpol⟩ := e00cfg_facts
  have hrib := (facts v).fromRib
  have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
  rw [hpp] at hred
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  obtain ⟨o, ho, y0, rfl, hy0⟩ := of_triple_ok (redistVc p pol hpol x0 hx0n hx0c)
  have hmemPol : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if network.routers[v].config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simp only [Fin.getElem_fin] at hrib
    simp [hrib]
  obtain ⟨zs, hzs⟩ := collect_each horig hmemPol
  have hzs' := hzs
  simp only [hred, Option.bind_some, hcfg, hpol] at hzs'
  have hy0z : y0 ∈ zs := by
    refine collect_mem hzs' (x := x0) (Array.mem_toList_iff.mpr hx0) (zs := #[y0]) ?_ (by simp)
    simp [ho, bind, Except.bind, pure, Except.pure]
  have hy0o : y0 ∈ originated := collect_mem horig hmemPol hzs hy0z
  obtain ⟨y1, hy1, hy1n⟩ := FatTree.Sol.localBest_network (p := p) hy0o
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨c, hc, ?_⟩
  have h1 := congrArg Prod.fst hck
  simp only [sourceKey] at h1
  rw [h1, hy1n, redistribute_network ho, hx0n]


/-- **The CB-root of `edge0_0`**: once its main RIB has the connected route, its update selects
its local route to the destination. -/
theorem root_step {v : Fin n} (h0 : role v = 0) {Y : Fin n → RouterState}
    (hY : ∀ w, Inv w (Y w)) (hown : QConn v (Y v)) :
    QRoute v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd, -⟩ := step_inv v hY
  rw [hupd]
  obtain ⟨p, cands, hp, hc, hsel⟩ := bgp_parts v hst
  obtain ⟨c, hcm, hcn⟩ := cand_exists h0 hown hp hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hcm
  have hbc := mem_selectBgp (Or.inr hb)
  rw [← hsel] at hb
  have hbl : PLocal b := cands_local h0 hY hp hc b hbc (inBlock_iff.mpr (hbn.trans hcn))
  refine ⟨b, hb, hbn.trans hcn, ?_, Or.inr h0⟩
  rw [h0]; exact hbl

/-! ## The CB-graph -/

/-- A root for each router's own connected routes, and `edge0_0`'s local route. -/
def roots : List (IndexedCBGraph.Root n Nat) :=
  (List.finRange n).map (fun v => { router := v, concl := 0 }) ++
    (List.finRange n).filterMap fun (v : Fin n) =>
      if role v = 0 then some { router := v, own := [0], concl := 1 } else none

/-- An edge for each link over which the destination spreads. -/
def edges : List (IndexedCBGraph.Edge n Nat) :=
  (List.finRange n).flatMap fun (v : Fin n) =>
    (network.routers[v].bgpLinks.toList.filter fun l => deliverB (role l.sender) (role v)).filterMap
      fun l => if h : l.sender < n then
        some { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 } else none

theorem mem_edges {e : IndexedCBGraph.Edge n Nat} (he : e ∈ edges) :
    ∃ (v : Fin n) (l : BgpLink), l ∈ network.routers[v].bgpLinks ∧
      deliverB (role l.sender) (role v) = true ∧
      ∃ h : l.sender < n, e = { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 } := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_filter] at he
  obtain ⟨v, -, l, ⟨hl, hd⟩, he⟩ := he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, Array.mem_toList_iff.mp hl, hd, h, rfl⟩
  · cases he

theorem mem_roots {r : IndexedCBGraph.Root n Nat} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = 0) ∨ (role r.router = 0 ∧ r.own = [0] ∧ r.concl = 1) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_filterMap] at hr
  rcases hr with ⟨v, rfl⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · by_cases h : role v = 0
    · simp only [h, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      exact Or.inr ⟨h, rfl, rfl⟩
    · simp [h] at hv

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

def graph : SystemCBGraph network.system (Quiet network) Nat ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, -, hd, h, rfl⟩ := mem_edges he
    intro heq
    have : l.sender = v.val := congrArg Fin.val heq
    have := (deliverB_ne hd).2
    simp_all
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    cases hx
    obtain ⟨st, -, hupd, hinv⟩ := step_inv v hY
    show Inv v (network.system.update v Y #[])
    rw [hupd]; exact hinv
  root_update r hr Y x hx hY hown := by
    cases hx
    rcases mem_roots hr with ⟨-, hc⟩ | ⟨h0, ho, hc⟩
    · rw [hc]
      exact conn_update r.router hY
    · rw [hc]
      have := hown 0 (by rw [ho]; simp)
      exact root_step h0 hY this
  edge_update e he Y x hx hY hprem hown := by
    cases hx
    obtain ⟨v, l, hl, hd, h, rfl⟩ := mem_edges he
    exact edge_step hl hd h hY hprem (hown 0 (by simp))


/-! ## Connectivity -/

open IndexedCBGraph in
theorem conn0 (v : Fin n) : Connected roots edges v 0 :=
  .root { router := v, concl := 0 } (by simp [roots]) (by simp)

open IndexedCBGraph in
/-- Every router's route predicate is connected, from `edge0_0` along the links that deliver
the destination, which go from a role to a higher one. -/
theorem conn1 : ∀ k (v : Fin n), role v < k → Connected roots edges v 1 := by
  intro k
  induction k with
  | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro v hv
    rcases (facts v).feeds with h0 | ⟨l, hl, hd⟩
    · refine .root { router := v, own := [0], concl := 1 } ?_ ?_
      · simp only [roots, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
        exact Or.inr ⟨v, by simp [h0]⟩
      · intro j hj
        simp only [List.mem_singleton] at hj
        subst hj
        exact conn0 v
    · have hs : l.sender < n := by
        have := (facts v).links l hl
        simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1.1
      refine .edge { src := ⟨l.sender, hs⟩, prem := 1, dst := v, own := [0], concl := 1 } ?_
        (ih _ (by have := (deliverB_ne hd).2; simp only at this ⊢; omega)) ?_
      · simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
          List.mem_filter]
        exact ⟨v, l, ⟨Array.mem_toList_iff.mpr hl, hd⟩, by simp [hs]⟩
      · intro j hj
        simp only [List.mem_singleton] at hj
        subst hj
        exact conn0 v

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine graph.eventuallyStable (X := network.init) (fun v => inv_empty v)
    ((List.finRange n).map fun v => (v, 1)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact conn1 (role v + 1) v (Nat.lt_succ_self _)
  · intro Y _ hQ i
    have h := hQ (i, 1) (by simp)
    obtain ⟨r, hr, hrn, -⟩ := h
    exact ⟨r, hr, hrn⟩

end FatTree.Guarded.K20.Sol
