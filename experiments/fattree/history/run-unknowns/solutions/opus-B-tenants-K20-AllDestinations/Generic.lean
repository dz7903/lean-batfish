import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.GlobalCheck

/-!
# The CB-graph of one destination

From the checks `Dest.ok` computed for a destination, a `SystemCBGraph` of the network whose
connected predicates give every edge router a BGP route for the destination.
-/

namespace FatTree.Tenants.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning IndexedCBGraph

attribute [local irreducible] FatTree.Tenants.K20.network

/-! ## Facts that do not depend on the destination -/

theorem hstep : network.stepCheck2 = true := by
  have h := globalB_true; simp only [globalB, Bool.and_eq_true] at h; exact h.1

theorem hrouter (i : Fin network.size) :
    (network.routers[i.val]'i.isLt).index = i.val ∧ routerFactsB (network.routers[i.val]'i.isLt) = true := by
  have h := globalB_true
  simp only [globalB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 i (List.mem_finRange i)

theorem states_val (Y : network.system.States) (i : Fin network.size) :
    network.states Y i.val = Y i :=
  dif_pos i.isLt

theorem states_lt (Y : network.system.States) {k : Nat} (h : k < network.size) :
    network.states Y k = Y ⟨k, h⟩ :=
  dif_pos h

/-- The update of router `v`, with no input, is the result of its step. -/
theorem update_step (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) :
    ∃ st, (network.routers[v.val]'v.isLt).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok2 network hstep v Y #[] (by simp)


/-! ## Parts of an update -/

structure Facts (r : Router) : Prop where
  ospf : r.ospf = none
  ospfLinks : r.ospfLinks = #[]
  isis : r.isis = none
  isisLinks : r.isisLinks = #[]
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ann : r.announcements = #[]
  ext : r.externalPeers = #[]
  admin : r.config.keepsAdmin = true
  fromRib : r.config.exportBgpFromBgpRib = true
  fwd : ∀ y ∈ r.base, y.nonForwarding = false
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[]
  links : ∀ l ∈ r.bgpLinks, l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
    ∃ y ∈ r.base, y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
      y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false

theorem facts_of {r : Router} (h : routerFactsB r = true) : Facts r := by
  simp only [routerFactsB, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Array.all_eq_true', Bool.not_eq_true', decide_eq_true_eq, Array.any_eq_true, beq_iff_eq,
    and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_⟩
  · split at h12
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h12
      exact ⟨p, hp, h12.1, h12.2⟩
    · cases h12
  · intro l hl
    obtain ⟨a, b, c, d, i, hi, e⟩ := h13 l hl
    exact ⟨a, b, c, d, _, Array.getElem_mem hi, e⟩

theorem facts (v : Fin network.size) : Facts network.routers[v] := facts_of (hrouter v).2

theorem index_eq (v : Fin network.size) : network.routers[v].index = v.val := (hrouter v).1


theorem step_main {v : Fin network.size} {X : Nat → RouterState} {st : RouterState} {x : Input}
    (h : network.routers[v].step network.routers X x = .ok st) :
    st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have F := facts v
  obtain ⟨p, hp, hmp, _⟩ := F.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ := step_parts h
  simp only [Router.ospfStep, F.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  subst hospf
  simp only [Router.isisStep, F.isis, pure, Except.pure, Except.ok.injEq] at hisis
  subst hisis
  unfold Router.activeStatics at hstat
  rw [F.statics] at hstat
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hstat
  subst hstat
  unfold Router.generated at hgens
  simp only [F.gens, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgens
  subst hgens
  rw [hmain, hp]
  simp [exposed, hmp]

theorem step_cands {v : Fin network.size} {X : Nat → RouterState} {st : RouterState} {x : Input}
    (h : network.routers[v].step network.routers X x = .ok st) :
    ∃ p, network.routers[v].bgp = some p ∧ ∃ cands,
      network.routers[v].bgpCandidates network.routers p X (X network.routers[v].index)
        (Rib.ofRoutes (X network.routers[v].index).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (X network.routers[v].index).main) (X network.routers[v].index).bgp cands := by
  obtain ⟨p, hp, _, _⟩ := (facts v).bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  exact ⟨p, hp, Router.bgpStep_cands hp hbgp⟩


theorem mem_rs_of_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y ∈ rs ∧ y.nonRouting = false := by
  have := Array.mem_filter.mp (mem_bestBy hy)
  exact ⟨this.1, by simpa using this.2⟩

theorem best_mem_cands {p : BgpProcess} {main : Rib} {old cands : Array Route} {st : RouterState}
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) main old cands) {y : Route}
    (hy : y ∈ st.bgpBest) : y ∈ cands := by
  have : y ∈ (selectBgp (Bgp.ribSettings p) main old cands).2 := by rw [← hsel]; exact hy
  exact mem_selectBgp (Or.inr this)

/-- After an update, the main RIB resolves the addresses of the router's BGP neighbors. -/
theorem resolvable_after {v : Fin network.size} {X : Nat → RouterState} {st : RouterState}
    {x : Input} (hx : x = #[]) (h : network.routers[v].step network.routers X x = .ok st) :
    ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes st.main) l.session.remoteIp = true := by
  intro l hl
  have F := facts v
  obtain ⟨_, _, _, _, s, hs, hsn, hsa, hsm, hsr⟩ := F.links l hl
  have hmain := step_main h
  obtain ⟨p, hp, cands, hc, hsel⟩ := step_cands h
  obtain ⟨p', hp', _, hagg⟩ := F.bgp
  rw [hp] at hp'; cases hp'
  have hs' : s ∈ (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)).filter
      (!·.nonRouting) := Array.mem_filter.mpr ⟨Array.mem_append_left _ hs, by simp [hsr]⟩
  obtain ⟨y, hy, hyn, hyp⟩ := bestBy_least (key := Rib.mainPreference) hs'
  have hy' : y ∈ mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := hy
  obtain ⟨hyrs, hynr⟩ := mem_rs_of_mainRib hy'
  rcases Array.mem_append.mp hyrs with hyb | hyb
  · rw [hmain]
    exact resolvable_mainRib hy' (F.fwd y hyb) (by decide) (hyn.trans hsn)
  · exfalso
    have hyc := best_mem_cands hsel (Array.mem_filter.mp hyb).1
    have := bgpCandidates_admin hc F.admin F.ann hagg (m := 1) (by intro e he; rw [F.ext] at he; simp at he)
      (fun l hl => (F.links l hl).2.2.2.1) y hyc hynr
    simp only [Rib.morePreferred, Rib.mainPreference, hsa, hsm, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_iff_eq] at hyp
    omega


/-! ## One destination -/

section Dest

variable (D : Dest)

theorem ok_parts (hD : D.ok = true) :
    (∀ r ∈ network.routers, network.blockRouterCheck (blk D.d) D.Uf (fun _ _ => #[]) r = true) ∧
    originB D = true ∧ othersB D = true ∧ (∀ e ∈ D.edges, edgeOkB D e = true) ∧
    (∀ v ∈ targets, chainsOk D.roots D.edges 0 v 0
      ((Search.make D.roots D.edges).findChains 1 v 0) = true) := by
  simp only [Dest.ok, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true] at hD
  exact ⟨hD.1.1.1.1, hD.1.1.1.2, hD.1.1.2, hD.1.2, hD.2⟩

/-- The invariant: every route for the destination is one of the computed routes. -/
def Inv (v : Fin network.size) (s : RouterState) : Prop := KeepsBlock (blk D.d) (D.Uf v.val) s

variable {D}

theorem mem_router (v : Fin network.size) : network.routers[v] ∈ network.routers :=
  Array.getElem_mem v.isLt

theorem keeps_step (hD : D.ok = true) {v : Fin network.size} {Y : network.system.States}
    {st : RouterState} (hY : ∀ w, Inv D w (Y w))
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Inv D v st := by
  have F := facts v
  have hc := (ok_parts D hD).1 _ (mem_router v)
  have := step_block h hc (by rw [index_eq, states_val]; exact hY v) (by simp)
    (by rw [F.ospfLinks]; simp) (by rw [F.isisLinks]; simp)
    (fun l hl => by rw [states_lt Y (F.links l hl).1]; exact hY _)
  rw [index_eq] at this
  exact this

theorem inv_update (hD : D.ok = true) (v : Fin network.size) (Y : network.system.States)
    (x : Input) (hx : Quiet network v x) (hY : ∀ w, Inv D w (Y w)) :
    Inv D v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y x hx
  rw [heq]
  exact keeps_step hD hY hst



/-- What the origin's checks give. -/
structure OriginFacts (D : Dest) (hlt : D.o < network.size) : Prop where
  conn_base : D.conn ∈ (network.routers[D.o]'hlt).base
  conn_net : D.conn.network = D.d
  conn_nr : D.conn.nonRouting = false
  base_only : ∀ y ∈ (network.routers[D.o]'hlt).base, y.network = D.d → y = D.conn
  U_o : ∀ x ∈ D.Uf D.o, blk D.d x.network = true → x = D.conn ∨
    (x.nonRouting = true ∧ x.bgp.map (·.receivedFrom) = some .self)
  orig : ∀ p, (network.routers[D.o]'hlt).bgp = some p →
    (∀ nm ∈ bgpOrigination (network.routers[D.o]'hlt).config p,
      match nm.1.bind (network.routers[D.o]'hlt).config.routingPolicies.find? with
      | some pol => inU (blk D.d) (D.Uf D.o) (fun x => fitsOpt (blk D.d) D.U'
          (Bgp.redistribute (network.routers[D.o]'hlt).config p pol nm.2 x)) = true
      | none => True) ∧
    (∃ nm ∈ bgpOrigination (network.routers[D.o]'hlt).config p, ∃ pol y,
      nm.1.bind (network.routers[D.o]'hlt).config.routingPolicies.find? = some pol ∧
      Bgp.redistribute (network.routers[D.o]'hlt).config p pol nm.2 D.conn = .ok (some y))
  links : ∀ l ∈ (network.routers[D.o]'hlt).bgpLinks, ∀ k, network.routers[l.sender]? = some k →
    inU (blk D.d) (D.Uf l.sender)
      (sendFitsB (blk D.d) D.U' k l.session.reverse (network.routers[D.o]'hlt).config l.session) = true

theorem originFacts (hD : D.ok = true) : ∃ hlt : D.o < network.size, OriginFacts D hlt := by
  have h := (ok_parts D hD).2.1
  unfold originB at h
  split at h
  · rename_i hlt
    refine ⟨hlt, ?_⟩
    simp only [Bool.and_eq_true, Array.all_eq_true', Array.contains_iff_mem, beq_iff_eq,
      Bool.not_eq_true', bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨h1, h2, h3, fun y hy hyd => (h4 y hy).resolve_left (by simpa using hyd), ?_, ?_, ?_⟩
    · intro x hx hb
      rcases h5 x hx with (h | h) | h
      · rw [hb] at h; cases h
      · exact Or.inl h
      · exact Or.inr h
    · intro p hp
      rw [hp] at h6
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h6
      refine ⟨fun nm hnm => ?_, ?_⟩
      · have := h6.1 nm hnm
        split at this
        · rename_i pol hpol; rw [hpol]; exact this
        · rename_i hpol; rw [hpol]; trivial
      · obtain ⟨nm, hnm, hh⟩ := h6.2
        split at hh
        · rename_i pol hpol
          split at hh
          · rename_i y hy; exact ⟨nm, hnm, pol, y, hpol, hy⟩
          · cases hh
        · cases hh
    · intro l hl k hk
      have := h7 l hl
      rw [hk] at this
      exact this
  · cases h



/-- The origin's BGP candidates for the destination are among `U'`: they are BGP routes it
originates. -/
theorem origin_cands {hlt : D.o < network.size} (OF : OriginFacts D hlt)
    {Y : network.system.States} (hY : ∀ w, Inv D w (Y w)) {p : BgpProcess} {cands : Array Route}
    {oldMain : Rib} (hp : (network.routers[D.o]'hlt).bgp = some p)
    (h : (network.routers[D.o]'hlt).bgpCandidates network.routers p (network.states Y)
      (Y ⟨D.o, hlt⟩) oldMain #[] = .ok cands) :
    ∀ c ∈ cands, blk D.d c.network = true → c ∈ D.U' := by
  have F := facts ⟨D.o, hlt⟩
  obtain ⟨p', hp', _, hagg⟩ := F.bgp
  change (network.routers[D.o]'hlt).bgp = some p' at hp'
  rw [hp] at hp'; cases hp'
  have hold := Every.ofKeeps (hY ⟨D.o, hlt⟩)
  have horigc := (OF.orig p hp).1
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro c hc hcb
  have hfits : Fits (blk D.d) D.U' c := by
    rcases Array.mem_append.mp (mem_evictSameSource hc) with hc | hc
    · rcases Array.mem_append.mp hc with hc | hc
      · have hc := mem_localBest hc
        obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hc
        have hck := horigc (name, mech) (by simpa [bgpOrigination] using hnm)
        simp only [] at hzs hck
        split at hzs
        · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
        · rename_i pol hpol
          rw [hpol] at hck
          simp only [] at hck
          obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
          have hred := mem_ret_toArray hws hy
          intro hcin
          have hxin : InBlock (blk D.d) x := by
            show blk D.d x.network = true; rw [← redistribute_network hred]; exact hcin
          have hxU := hold.1 x (Array.mem_toList_iff.mp hx) hxin
          exact fits_of_fitsOpt (of_inU hck hxU hxin) hred hcin
      · have hc := (Array.mem_filter.mp hc).1
        rcases Array.mem_append.mp hc with hc | hc
        · rcases Array.mem_append.mp hc with hc | hc
          · obtain ⟨a, ha, _, _, _⟩ := mem_collect hannd hc
            have : a ∈ (network.routers[D.o]'hlt).announcements := Array.mem_toList_iff.mp ha
            rw [show (network.routers[D.o]'hlt).announcements = #[] from F.ann] at this
            simp at this
          · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hc
            have hl := Array.mem_toList_iff.mp hl
            split at hzs
            · rename_i k hk
              have hU := OF.links l hl k hk
              have hlf := F.links l hl
              obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
              obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
              refine received_fits hxs ?_ hlf.2.1 ?_ hU (Array.mem_toList_iff.mp hx)
                (mem_ret_toArray hws hy)
              · rw [states_lt Y hlf.1]; exact hY _
              · intro g hg; rw [hlf.2.2.1] at hg; simp at hg
            · simp [throw, throwThe, MonadExceptOf.throw] at hzs
        · obtain ⟨a, ha, _, _, _⟩ := mem_collect hextl hc
          simp at ha
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs c hc
      rw [hagg] at ha; simp at ha
  exact hfits hcb



end Dest

/-! ## Locally originated routes -/

theorem set_keeps {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) {n : Prefix} (h : ∃ z ∈ acc, z.network = n) :
    ∃ z ∈ acc.set! i r, z.network = n := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, hnet.symm⟩
    exact Array.mem_iff_getElem.mpr ⟨i, by simp [Array.set!, hi],
      Array.getElem_setIfInBounds_self _⟩
  · refine ⟨acc[j], ?_, rfl⟩
    exact Array.mem_iff_getElem.mpr ⟨j, by simp [Array.set!, hj],
      Array.getElem_setIfInBounds_ne hj hij⟩

theorem foldl_net {f : Array Route → Route → Array Route}
    (h1 : ∀ acc r n, (∃ z ∈ acc, z.network = n) → ∃ z ∈ f acc r, z.network = n)
    (h2 : ∀ acc r, ∃ z ∈ f acc r, z.network = r.network) :
    ∀ (l : List Route) acc n, ((∃ z ∈ acc, z.network = n) ∨ ∃ y ∈ l, y.network = n) →
      ∃ z ∈ l.foldl f acc, z.network = n := by
  intro l
  induction l with
  | nil => intro acc n h; simpa using h
  | cons a as ih =>
    intro acc n h
    apply ih
    rcases h with h | ⟨y, hy, hyn⟩
    · exact Or.inl (h1 acc a n h)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl (hyn ▸ h2 acc y)
      · exact Or.inr ⟨y, hy, hyn⟩

theorem localBest_net {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net ?_ ?_ rs.toList #[] _ (Or.inr ⟨y, Array.mem_toList_iff.mpr hy, rfl⟩)
  · intro acc r n h
    simp only []
    split
    · obtain ⟨z, hz, hzn⟩ := h; exact ⟨z, Array.mem_push_of_mem _ hz, hzn⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · refine set_keeps hlt ?_ h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
      · exact h
  · intro acc r
    simp only []
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · refine ⟨r, ?_, rfl⟩
        exact Array.mem_iff_getElem.mpr ⟨i, by simp [Array.set!, hlt],
          Array.getElem_setIfInBounds_self _⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hp.1⟩


/-! ## The converged predicates -/

section Preds

variable (D : Dest)

/-- A best route the router sends: it originated it, or it is active in its main RIB. -/
def Keep (s : RouterState) (r : Route) : Prop :=
  r.bgp.map (·.receivedFrom) = some .self ∨ (Rib.ofRoutes s.main).isActive r = true

def Q (v : Fin network.size) (i : Nat) (s : RouterState) : Prop :=
  match i with
  | 0 => ∃ r ∈ s.bgpBest, r.network = D.d ∧ r.bgp.isSome = true ∧ Keep s r
  | 1 => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true
  | _ => D.conn ∈ s.main

variable {D}

/-- The origin selects a route it originates, once its connected route is in its main RIB. -/
theorem origin_route {hlt : D.o < network.size} (OF : OriginFacts D hlt)
    {Y : network.system.States} (hY : ∀ w, Inv D w (Y w))
    (hconn : D.conn ∈ (Y ⟨D.o, hlt⟩).main) {st : RouterState}
    (h : network.routers[(⟨D.o, hlt⟩ : Fin network.size)].step network.routers
      (network.states Y) #[] = .ok st) :
    ∃ r ∈ st.bgpBest, r.network = D.d ∧ r.bgp.isSome = true ∧ Keep st r := by
  obtain ⟨p, hp, cands, hc, hsel⟩ := step_cands h
  rw [index_eq, states_val Y] at hc hsel
  have e : network.routers[(⟨D.o, hlt⟩ : Fin network.size)] = network.routers[D.o]'hlt := rfl
  rw [e] at hp hc
  have hsub := origin_cands OF hY hp hc
  obtain ⟨nm, hnm, pol, y, hpol, hy⟩ := (OF.orig p hp).2
  -- A candidate for the destination.
  have hcand : ∃ c ∈ cands, c.network = D.d := by
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, h⟩ := bind_ok hc
    obtain ⟨announced, hannd, h⟩ := bind_ok h
    obtain ⟨received, hrecv, h⟩ := bind_ok h
    obtain ⟨external, hextl, h⟩ := bind_ok h
    obtain ⟨aggs, haggs, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hnm' : nm ∈ (if (network.routers[D.o]'hlt).config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    have hzs' := hzs
    obtain ⟨name, mech⟩ := nm
    simp only [] at hzs' hpol hy
    rw [hpol] at hzs'
    have hyz : y ∈ zs := collect_mem hzs' (x := D.conn) (zs := #[y])
      (Array.mem_toList_iff.mpr hconn) (by simp [hy, bind, Except.bind, pure, Except.pure])
      (by simp)
    have hyo : y ∈ originated := collect_mem horig hnm' hzs hyz
    obtain ⟨z, hz, hzn⟩ := localBest_net (p := p) hyo
    obtain ⟨c, hc, hck⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hz) :
        z ∈ localBest p originated ++ _ ++ aggs)
    refine ⟨c, hc, ?_⟩
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, hzn, redistribute_network hy, OF.conn_net]
  obtain ⟨c, hc', hcn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y ⟨D.o, hlt⟩).main) (old := (Y ⟨D.o, hlt⟩).bgp) hc'
  have hb' : b ∈ st.bgpBest := by
    have : b ∈ (st.bgp, st.bgpBest).2 := by rw [hsel]; exact hb
    exact this
  have hbU := hsub b (best_mem_cands hsel hb') (by simp [blk, hbn, hcn])
  have hbU' := Array.mem_filter.mp hbU
  rcases OF.U_o b hbU'.1 (by simp [blk, hbn, hcn]) with hbc | ⟨_, hself⟩
  · simp [hbc] at hbU'
  · refine ⟨b, hb', hbn.trans hcn, ?_, Or.inl hself⟩
    cases hbb : b.bgp with
    | none => rw [hbb] at hself; cases hself
    | some _ => rfl



theorem conn_after (hD : D.ok = true) {hlt : D.o < network.size} (OF : OriginFacts D hlt)
    {Y : network.system.States} (hY : ∀ w, Inv D w (Y w)) {st : RouterState}
    (h : network.routers[(⟨D.o, hlt⟩ : Fin network.size)].step network.routers
      (network.states Y) #[] = .ok st) :
    D.conn ∈ st.main := by
  have hmain := step_main h
  have hinv := keeps_step hD hY h
  rw [hmain]
  apply mem_mainRib_of_only (Array.mem_append_left _ OF.conn_base) OF.conn_nr
  intro y hy hyn hynr
  rcases Array.mem_append.mp hy with hyb | hyb
  · exact OF.base_only y hyb (hyn.trans OF.conn_net)
  · have hyb' := (Array.mem_filter.mp hyb).1
    have hyin : blk D.d y.network = true := by simp [blk, hyn, OF.conn_net]
    have hyU := (Every.ofKeeps hinv).2.2.1 y hyb' hyin
    rcases OF.U_o y hyU hyin with h | ⟨h, _⟩
    · exact h
    · rw [h] at hynr; cases hynr

theorem mem_mainRib_sameKey {rs : Array Route} {b : Route} (hb : b ∈ rs)
    (hnr : b.nonRouting = false)
    (hsame : ∀ y ∈ rs, y.network = b.network → y.nonRouting = false →
      Rib.mainPreference y = Rib.mainPreference b) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = b.network
  · right
    rw [hsame y hy hyn (by simpa using hynr)]
    simp [Rib.morePreferred]
  · left; exact hyn

theorem othersFacts (hD : D.ok = true) (v : Fin network.size) (hv : v.val ≠ D.o) :
    (∀ y ∈ network.routers[v].base, blk D.d y.network = false) ∧
    ∀ x ∈ D.Uf v.val, blk D.d x.network = true → x.bgp.isSome = true ∧
      x.nonRouting = false ∧ Rib.mainPreference x = Rib.mainPreference (D.Uf v.val)[0]! := by
  have h := (ok_parts D hD).2.2.1
  simp only [othersB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h v (List.mem_finRange v) with h | h
  · exact absurd h hv
  · simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at h
    refine ⟨fun y hy => ?_, fun x hx hxb => ?_⟩
    · have := h.1 y hy
      simpa [outsideB] using this
    · rcases h.2 x hx with h' | h'
      · rw [hxb] at h'; cases h'
      · exact ⟨h'.1.1, by simpa using h'.1.2, h'.2⟩

theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hfr : k.config.exportBgpFromBgpRib = true) {r : Route}
    (hr : r ∈ ks.bgpBest) (hkeep : Keep ks r) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  rcases hkeep with hself | hact
  · unfold Router.exports at hx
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
      · simp [hfr, hself, he, bind, Except.bind, pure, Except.pure]
    refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_
      (by simp)
    simp only [hap]
    rfl
  · exact exports_mem hx hp hap hr hact he



theorem edge_facts (hD : D.ok = true) {e : Edge network.size Nat} (he : e ∈ D.edges) :
    e.prem = 0 ∧ e.concl = 0 ∧ e.own = [1] ∧ e.src ≠ e.dst ∧ e.dst.val ≠ D.o ∧
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      liveB D network.routers[e.src] network.routers[e.dst] l = true := by
  have h := (ok_parts D hD).2.2.2.1 e he
  simp only [edgeOkB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Array.any_eq_true,
    and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, i, hi, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, _, Array.getElem_mem hi, h6, h7⟩

theorem edge_step (hD : D.ok = true) {e : Edge network.size Nat} (he : e ∈ D.edges)
    {Y : network.system.States} (hY : ∀ w, Inv D w (Y w)) (hsrc : Q D e.src 0 (Y e.src))
    (hdst : Q D e.dst 1 (Y e.dst)) {st : RouterState}
    (h : network.routers[e.dst].step network.routers (network.states Y) #[] = .ok st) :
    Q D e.dst 0 st := by
  obtain ⟨_, _, _, _, hdo, l, hl, hls, hlive⟩ := edge_facts hD he
  obtain ⟨r, hr, hrn, hrb, hrk⟩ := hsrc
  have hrin : blk D.d r.network = true := by simp [blk, hrn]
  have hrU : r ∈ D.Uf e.src.val := (Every.ofKeeps (hY e.src)).2.2.1 r hr hrin
  unfold liveB at hlive
  rw [Array.all_eq_true'] at hlive
  have hl1 := hlive r (by rw [index_eq]; exact hrU)
  simp only [hrin, hrb, Bool.not_true, Bool.false_or] at hl1
  split at hl1
  case h_2 => cases hl1
  rename_i e' he'
  split at hl1
  case h_2 => cases hl1
  rename_i z hz
  obtain ⟨p, hp, cands, hc, hsel⟩ := step_cands h
  have hk : network.routers[l.sender]? = some network.routers[e.src] := by
    rw [hls]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hX : network.states Y l.sender = Y e.src := by rw [hls]; exact states_val Y e.src
  have hxs' := hxs
  rw [hX] at hxs'
  have Fs := facts e.src
  obtain ⟨ps, hps, _, _⟩ := Fs.bgp
  have hap := ((facts e.dst).links l hl).2.1
  have he'xs := exports_mem_keep hxs' hps hap Fs.fromRib hr hrk he'
  have hres : resolvedIn (Rib.ofRoutes ((network.states Y) network.routers[e.dst].index).main) z
      = true := by
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hl1
      simp only [beq_iff_eq] at hl1
      subst hl1
      rw [index_eq, states_val]
      simp [hdst l hl]
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e' he'xs z hz hres
  have hyn : y.network = D.d := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he').1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes ((network.states Y) network.routers[e.dst].index).main)
    (old := ((network.states Y) network.routers[e.dst].index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have : b ∈ (st.bgp, st.bgpBest).2 := by rw [hsel]; exact hb
    exact this
  have hbd : b.network = D.d := hbn.trans hyn
  have hbin : blk D.d b.network = true := by simp [blk, hbd]
  have hinv := keeps_step hD hY h
  have hbU := (Every.ofKeeps hinv).2.2.1 b hb' hbin
  obtain ⟨hbase, hU⟩ := othersFacts hD e.dst hdo
  obtain ⟨hbb, hbnr, hbkey⟩ := hU b hbU hbin
  refine ⟨b, hb', hbd, hbb, Or.inr ?_⟩
  rw [step_main h]
  apply isActive_mainRib
  apply mem_mainRib_sameKey (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩))
    hbnr
  intro y hy hyn hynr
  have hyin : blk D.d y.network = true := by simp [blk, hyn, hbd]
  rcases Array.mem_append.mp hy with hyb | hyb
  · rw [hbase y hyb] at hyin; cases hyin
  · have hyU := (Every.ofKeeps hinv).2.2.1 y (Array.mem_filter.mp hyb).1 hyin
    rw [(hU y hyU hyin).2.2, hbkey]

end Preds


/-! ## The CB-graph and its conclusion -/

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem roots_cases {D : Dest} {r : Root network.size Nat} (hr : r ∈ D.roots) :
    (∃ v, r = { router := v, concl := 1 }) ∨
    ∃ hlt : D.o < network.size, r = { router := ⟨D.o, hlt⟩, concl := 2 } ∨
      r = { router := ⟨D.o, hlt⟩, own := [2], concl := 0 } := by
  unfold Dest.roots at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    exact Or.inl ⟨v, rfl⟩
  · split at hr
    · rename_i hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact Or.inr ⟨hlt, hr⟩
    · simp at hr

/-- The CB-graph of a destination that passes the checks. -/
def graph (D : Dest) (hD : D.ok = true) :
    SystemCBGraph network.system (Quiet network) Nat ({} : RouterState) where
  Inv := Inv D
  Q := Q D
  roots := D.roots
  edges := D.edges
  edge_ne e he := (edge_facts hD he).2.2.2.1
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := inv_update hD v Y x hx hY
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, heq⟩ := update_step r.router Y x hx
    rw [heq]
    rcases roots_cases hr with ⟨v, rfl⟩ | ⟨hlt, rfl | rfl⟩
    · exact resolvable_after rfl hst
    · obtain ⟨hlt', OF⟩ := originFacts hD
      exact conn_after hD OF hY hst
    · obtain ⟨hlt', OF⟩ := originFacts hD
      exact origin_route OF hY (hown 2 (by simp)) hst
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨hprem, hconcl, hownl, _⟩ := edge_facts hD he
    obtain ⟨st, hst, heq⟩ := update_step e.dst Y x hx
    rw [heq, hconcl]
    rw [hprem] at hQ
    exact edge_step hD he hY hQ (hown 1 (by simp [hownl])) hst

theorem reach (D : Dest) (hD : D.ok = true) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network D.d) := by
  refine (graph D hD).eventuallyStable (X := network.init) (fun _ => keepsBlock_empty)
    (targets.map (·, 0)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
    have hc := connected_of_chainsOk (F := []) ((ok_parts D hD).2.2.2.2 v hv) [] (by simp) (by simp)
    simp only [avoiding_nil] at hc
    exact hc
  · intro Y _ hQ i hi
    have hv : i ∈ targets :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simpa [isEdgeB, IsEdge] using hi⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ (i, 0) (List.mem_map.mpr ⟨i, hv, rfl⟩)
    exact ⟨r, hr, hrn⟩

end FatTree.Tenants.K20.Trial
