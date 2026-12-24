import experiments.fattree.runs.trial.Inv

/-!
# The converges-before graph

The invariant (`Inv`): every router keeps the destination within its interface. The converged
predicates (`Q`): `conn`, the router's main RIB resolves the next hops of its BGP sessions (and,
at `edge0_0`, holds the connected server subnet); `sel`, the router selects a route for the
destination, one it can send on unless it is an edge router.

CB-roots: every router reaches `conn` in any update; `edge0_0` reaches `sel` once it is at
`conn`. CB-edges: along each link that delivers (`deliverTable`), a router reaches `sel` once
its neighbor is at `sel` and itself at `conn`.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory Std.WP
open LeanBatfish.Reasoning (redistribute_network importRoute_network exportRoute_network aggregateRoutes_network)

set_option maxRecDepth 100000
attribute [local irreducible] network snapshot

abbrev n : Nat := network.size

/-- The invariant of router `v`. -/
def Inv (v : Fin n) (x : RouterState) : Prop := KeepsBlockP block (Pof v) x

theorem states_keeps {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (Pof k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, _⟩
  · exact keepsBlockP_empty

theorem states_self (Y : Fin n → RouterState) (v : Fin n) : network.states Y v = Y v := by
  simp [Network.states]

theorem update_eq (v : Fin n) (Y : Fin n → RouterState) (x : Input) :
    network.system.update v Y x = network.routers[v.val].update network.routers (network.states Y) x :=
  rfl

theorem inv_update (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  have hc := blockRouter v
  obtain ⟨hidx, hospfL, -⟩ := routerOk_parts v
  simp only [Fin.getElem_fin] at hc hidx hospfL
  rw [update_eq]
  unfold Router.update
  split
  · rename_i st hst
    have := step_blockP hst hc (by rw [hidx]; exact states_keeps hY v)
      (by intro a ha; rw [hx] at ha; simp at ha)
      (by intro l hl; rw [hospfL] at hl; simp at hl)
      (by intro l hl; exact states_keeps hY _)
      (by intro l hl; exact states_keeps hY _)
    rw [hidx] at this
    exact this
  · rw [hidx, states_self]; exact hY v

/-- A router's update succeeds. -/
theorem upd (v : Fin n) (Y : Fin n → RouterState) :
    ∃ st, network.routers[v.val].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st := by
  obtain ⟨st, h1, h2⟩ := update_ok network allOk_parts.2.2.2.2 v Y #[] (by simp)
  exact ⟨st, h1, h2⟩

/-! ## The converged predicates -/

inductive Pred where
  | conn | sel
  deriving DecidableEq, Repr, Hashable

def ConnQ (v : Fin n) (Y : RouterState) : Prop :=
  (∀ l ∈ network.routers[v.val].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes Y.main) l.session.remoteIp = true) ∧
  (v.val = o → ∃ c ∈ Y.main, c.bgp = none ∧ c.generated = false ∧ c.protocol = .connected ∧
    c.network = FatTree.dst)

def SelQ (v : Fin n) (Y : RouterState) : Prop :=
  ∃ r ∈ Y.bgpBest, r.network = FatTree.dst ∧ (role v = .edge ∨ (r.bgp.isSome = true ∧
    ((Rib.ofRoutes Y.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)))

def Q (v : Fin n) : Pred → RouterState → Prop
  | .conn => ConnQ v
  | .sel => SelQ v

/-! ## Every router resolves its sessions' next hops after any update -/

theorem conn_update (v : Fin n) (Y : Fin n → RouterState) :
    ConnQ v (network.system.update v Y #[]) := by
  obtain ⟨st, hstep, hupd⟩ := upd v Y
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hstep
  have hbase : ∀ y ∈ network.routers[v.val].base, y.nonRouting = false → y.admin = 0 →
      y.metric = 0 → y ∈ st.main := by
    intro y hy hnr ha hm
    rw [hmain]
    exact mem_mainRib_zero (by simp [Array.mem_append, hy]) hnr ha hm
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨-, -, -, -, -, y, hy, hnr, hnf, ha, hm, hnet⟩ := link_parts (i := v) hl
    have hy' := hbase y hy hnr ha hm
    rw [hmain] at hy' ⊢
    exact resolvable_mainRib hy' hnf y.network.len.isLt hnet
  · intro ho
    have hv : v = oF := Fin.ext ho
    subst hv
    obtain ⟨-, -, -, -, -, c, hc, hb, hg, hp, hn, hnr, ha, hm⟩ := origin_parts
    exact ⟨c, hbase c hc hnr ha hm, hb, hg, hp, hn⟩


theorem role_oF : role oF = .origin := origin_parts.1

theorem inBlock_of {x : Route} (h : x.network = FatTree.dst) : InBlock block x := by
  simp [InBlock, block, h]

/-! ## `edge0_0` selects its own route once its main RIB holds its server subnet -/

theorem sel_origin (Y : Fin n → RouterState) (hY : ∀ w, Inv w (Y w)) (hc : ConnQ oF (Y oF)) :
    SelQ oF (network.system.update oF Y #[]) := by
  obtain ⟨st, hstep, hupd⟩ := upd oF Y
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hstep
  obtain ⟨-, -, hexp, ⟨p, hp, hred, hind⟩, hfind, -⟩ := origin_parts
  obtain ⟨hidx, -, -, -, -, -, hann, -, -, -, -, -, -, ⟨p0, hp0, hagg, -⟩, -, -, -, -⟩ :=
    routerOk_parts oF
  simp only [Fin.getElem_fin] at hexp hp hidx hann hp0
  rw [hp] at hp0
  cases hp0
  have hcfg : network.routers[oF.val].config = configAt snapshot o := config_eq oF
  have hold : network.states Y network.routers[oF.val].index = Y oF := by
    rw [hidx]; exact states_self Y oF
  rw [hold] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcb, hcg, hcp, hcn⟩ := hc.2 rfl
  obtain ⟨a, ha, z, rfl⟩ := of_triple_ok (orig_some p c hcb hcg hcp hcn)
  have hm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[oF.val].config p := by
    simp [bgpOrigination, hexp]
  have hpol : p.redistributionPolicy.bind network.routers[oF.val].config.routingPolicies.find? =
      some redistPol := by
    rw [hred, hcfg]; exact hfind
  rw [← hcfg] at ha
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_originated hcands hm hpol hcm ha
  have hzn := redistribute_network ha
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y oF).main) (old := (Y oF).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y oF).main) (Y oF).bgp
      cands).2 := congrArg Prod.snd hsel
  have hbdst : b.network = FatTree.dst := by rw [hbn, hyn, hzn, hcn]
  refine ⟨b, hbest ▸ hb, hbdst, Or.inr ?_⟩
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rcases bgpCandidates_from' hcands hbc with
    ⟨name, mech, hnm, pol, hpol', x, hx, hxb⟩ | ⟨a, ha', -⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, hxb⟩ | ⟨a, ha', -⟩ | ⟨ys, hys, hb'⟩
  · simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hred, hcfg] at hpol'
      simp only [Option.bind_some] at hpol'
      rw [hfind] at hpol'
      cases hpol'
      have hxn : x.network = FatTree.dst := (redistribute_network hxb).symm.trans hbdst
      have hxP : P .origin x := by
        have := (Every.ofKeepsP (hY oF)).1 x hx (inBlock_of hxn)
        rwa [Pof, role_oF] at this
      rw [hcfg] at hxb
      have hres := (of_triple (orig_vc p _ x hxP hxn) hxb b rfl).2
      refine ⟨?_, Or.inr hres⟩
      cases hbb : b.bgp with
      | none => rw [hbb] at hres; cases hres
      | some _ => rfl
    · rw [hind] at hpol'; cases hpol'
  · rw [hann] at ha'; simp at ha'
  · exfalso
    obtain ⟨hlt, -, -, hadd, hgen, -⟩ := link_parts (i := oF) hl
    have hfit := received_fitsP hxs (states_keeps hY l.sender) hadd
      (fun g hg => Array.all_eq_true'.mp hgen g hg)
      (fun x hx hin => send_in oF hl hk hx hin) hx hxb
    have := hfit (inBlock_of hbdst)
    rw [role_oF] at this
    exact this
  · simp at ha'
  · obtain ⟨g, hg, hgn⟩ := aggregateRoutes_network hys b hb'
    have := Array.all_eq_true'.mp hagg g hg
    exact absurd (show block b.network = true from inBlock_of hbdst)
      (by rw [hgn]; exact outside_of_outsideB this)


/-! ## Along a delivering link, a router selects a route once its neighbor does -/

theorem delivers_src {a b : Role} (h : delivers a b = true) :
    a = .origin ∨ a = .aggr0 ∨ a = .core ∨ a = .aggr := by
  cases a <;> cases b <;> simp_all [delivers]

theorem delivers_dst {a b : Role} (h : delivers a b = true) :
    b = .edge ∨ b = .aggr0 ∨ b = .core ∨ b = .aggr := by
  cases a <;> cases b <;> simp_all [delivers]

theorem sel_edge {s : LinkSpec (Role × Role × Bool)} (hs : s ∈ deliverLinks)
    (hu : s.sender < n) (hv : s.receiver < n) (Y : Fin n → RouterState) (hY : ∀ w, Inv w (Y w))
    (hsrc : SelQ ⟨s.sender, hu⟩ (Y ⟨s.sender, hu⟩))
    (hown : ConnQ ⟨s.receiver, hv⟩ (Y ⟨s.receiver, hv⟩)) :
    SelQ ⟨s.receiver, hv⟩ (network.system.update ⟨s.receiver, hv⟩ Y #[]) := by
  obtain ⟨hsall, hflag⟩ := List.mem_filter.mp hs
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflag
  obtain ⟨hmain, hdel⟩ := hflag
  obtain ⟨v, l, hl, hsnd, hrcv, hses, hlab⟩ := allLinks_inv hsall
  have hv' : (⟨s.receiver, hv⟩ : Fin n) = v := Fin.ext hrcv
  rw [hv'] at hown ⊢
  generalize hu' : (⟨s.sender, hu⟩ : Fin n) = u at hsrc
  have huv : u.val = s.sender := by rw [← hu']
  -- The route the sender selected, and what the link does with it.
  obtain ⟨r, hr, hrn, hrq⟩ := hsrc
  have hdel' : delivers (role u) (role v) = true := by
    rw [hlab] at hdel; simpa [hsnd, huv] using hdel
  have hru : role u ≠ .edge := by
    rcases delivers_src hdel' with h | h | h | h <;> (rw [h]; decide)
  obtain ⟨hrsome, hrexp⟩ := hrq.resolve_left hru
  have hrP : P (role u) r := (Every.ofKeepsP (hY u)).2.2.1 r hr (inBlock_of hrn)
  have hpre : deliverTable.Pre s.label r := by
    rw [hlab]; exact ⟨by rw [← hsnd, ← huv]; exact hrP, hrsome⟩
  have ht0 := deliver_vc s hs r (fun p hp => by cases hp; exact hrn) hpre
  rw [hmain] at ht0
  have ht : Triple (transfer (configAt snapshot s.sender) (configAt snapshot s.receiver) s.session r)
      True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip s.session.remoteIp) (fun _ => False) := ht0
  obtain ⟨e, he, z, hz, hzn⟩ := through_of_triple ht
  -- The receiver's update.
  obtain ⟨st, hstep, hupd⟩ := upd v Y
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmainEq⟩ := step_parts hstep
  obtain ⟨hidx, hospf, hisis, -, -, -, -, -, -, -, -, -, hbase, ⟨p, hp, -, hmp⟩, -, -, -, -⟩ :=
    routerOk_parts v
  simp only [Fin.getElem_fin] at hidx hp hbase hl hospf hisis
  have hold : network.states Y network.routers[v.val].index = Y v := by
    rw [hidx]; exact states_self Y v
  rw [hold] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨hlt, -, hkbgp, hadd, -, -⟩ := link_parts (i := v) hl
  have hk : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsu : l.sender = u.val := hsnd.symm.trans huv.symm
  have hks : network.states Y l.sender = Y u := by rw [hsu]; exact states_self Y u
  have hxs0 := hxs
  rw [hks] at hxs
  have hcu : network.routers[l.sender].config = configAt snapshot s.sender := by
    rw [hsnd]; exact config_eq ⟨l.sender, hlt⟩
  have hcv : network.routers[v.val].config = configAt snapshot s.receiver := by
    rw [hrcv]; exact config_eq v
  rw [hses] at he hz
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkbgp
  have he' : Bgp.exportRoute network.routers[l.sender].config l.session.reverse r = .ok (some e) := by
    rw [hcu]; exact he
  have hemem : e ∈ xs := by
    rcases hrexp with hact | hself
    · exact exports_mem hxs hpk hadd hr hact he'
    · exact exports_mem_self hxs hpk hadd hr (export_fin ⟨l.sender, hlt⟩) hself he'
  have hz' : Bgp.importRoute network.routers[v.val].config l.session e = .ok (some z) := by
    rw [hcv]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hzn]
    simp only [Bool.or_eq_true]
    right
    rw [hses]
    exact hown.1 l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs0 e hemem z hz' hres
  have hyn : y.network = FatTree.dst := by
    have h1 : y.network = z.network := congrArg Prod.fst hyk
    rw [h1, (importRoute_network hz').1, (exportRoute_network he').1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd hsel
  have hbdst : b.network = FatTree.dst := hbn.trans hyn
  have hb' : b ∈ st.bgpBest := hbest ▸ hb
  by_cases hre : role v = .edge
  · exact ⟨b, hb', hbdst, Or.inl hre⟩
  -- Not an edge router: what it selects is active in its main RIB.
  have hvo : v.val ≠ o := by
    intro h
    have : role v = .origin := by rw [show role v = role o from congrArg role h]; exact origin_parts.1
    rcases delivers_dst hdel' with h' | h' | h' | h' <;>
      (rw [this] at h'; cases h')
  have hbase' : network.routers[v.val].base.all (outsideB block ·.network) = true := by
    apply Array.all_eq_true'.mpr
    intro y hy
    rcases hbase y hy with h | ⟨h, -⟩
    · exact h
    · exact absurd h hvo
  have hc := blockRouter v
  simp only [Fin.getElem_fin] at hc
  obtain ⟨others, hothers, hmain'⟩ := step_main_blockP hstep hc hbase'
    (by rw [hidx]; exact states_keeps hY v)
    (by intro l hl; rw [hospf] at hl; simp at hl)
    (by intro l hl; rw [hisis] at hl; simp at hl)
  have hinv : KeepsBlockP block (Pof v) st := by
    have := inv_update v Y #[] rfl hY
    rwa [hupd] at this
  have hPst : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → P (role v) x :=
    fun x hx hxn => (Every.ofKeepsP hinv).2.2.1 x hx (inBlock_of hxn)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  simp only [hp, hexp] at hmain'
  have hbP := hPst b hb' hbdst
  have hbnr : b.nonRouting = false := by
    rcases (show role v = .aggr0 ∨ role v = .core ∨ role v = .aggr by
      rcases delivers_dst hdel' with h | h | h | h
      · exact absurd h hre
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)) with h | h | h <;> rw [h] at hbP <;> exact hbP.2.2.1
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩), hbdst, hbnr⟩
  have hmoff := mem_mainRib hm
  have hmbest : m ∈ st.bgpBest := by
    rcases Array.mem_append.mp hmoff with h | h
    · exact absurd (inBlock_of hmn) (hothers m h)
    · exact (Array.mem_filter.mp h).1
  have hmP := hPst m hmbest hmn
  have hmsome : m.bgp.isSome = true := by
    rcases (show role v = .aggr0 ∨ role v = .core ∨ role v = .aggr by
      rcases delivers_dst hdel' with h | h | h | h
      · exact absurd h hre
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)) with h | h | h <;> rw [h] at hmP <;> exact hmP.1
  refine ⟨m, hmbest, hmn, Or.inr ⟨hmsome, Or.inl ?_⟩⟩
  rw [hmain']
  exact isActive_mainRib hm


/-! ## The graph -/

open IndexedCBGraph in
/-- The CB-roots: every router reaches `conn`; `edge0_0` then reaches `sel`. -/
def roots : List (Root n Pred) :=
  (List.finRange n).map (fun v => { router := v, concl := .conn }) ++
    [{ router := oF, own := [.conn], concl := .sel }]

open IndexedCBGraph in
/-- The CB-edges: one per delivering link. -/
def edgesL : List (Edge n Pred) :=
  deliverLinks.filterMap fun s =>
    if h : s.sender < n ∧ s.receiver < n then
      some { src := ⟨s.sender, h.1⟩, prem := .sel, dst := ⟨s.receiver, h.2⟩, own := [.conn],
             concl := .sel }
    else none

theorem mem_edgesL {e : IndexedCBGraph.Edge n Pred} (he : e ∈ edgesL) :
    ∃ s ∈ deliverLinks, ∃ h : s.sender < n ∧ s.receiver < n,
      e = { src := ⟨s.sender, h.1⟩, prem := .sel, dst := ⟨s.receiver, h.2⟩, own := [.conn],
            concl := .sel } := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i h
    exact ⟨s, hs, h, (Option.some.inj he).symm⟩
  · cases he

/-- **The converges-before graph** of the network for the destination. -/
def graph : SystemCBGraph network.system (FatTree.Quiet network) Pred ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edgesL
  edge_ne := by
    intro e he
    obtain ⟨s, hs, h, rfl⟩ := mem_edgesL he
    obtain ⟨v, l, hl, hsnd, hrcv, -, -⟩ := allLinks_inv (List.mem_filter.mp hs).1
    obtain ⟨-, hne, -⟩ := link_parts hl
    intro heq
    have : s.sender = s.receiver := congrArg Fin.val heq
    exact hne (by rw [← hsnd, this, hrcv])
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    have hx' : x = #[] := hx
    subst hx'
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact conn_update v Y
    · simp only [List.mem_singleton] at hr
      subst hr
      exact sel_origin Y hY (hown .conn (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    have hx' : x = #[] := hx
    subst hx'
    obtain ⟨s, hs, h, rfl⟩ := mem_edgesL he
    exact sel_edge hs h.1 h.2 Y hY hsrc (hown .conn (by simp))

end FatTree.Irregular.K20.Sol
