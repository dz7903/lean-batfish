import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.LinksDel

/-!
# One router's update

The invariant (`KeepsBlockP` with the interfaces `Iface`) is kept by every update, and the
converged predicates of the CB-graph are reached as its roots and edges say.
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree Std.WP

attribute [local irreducible] FatTree.Plain.K20.network

/-- Router `i`. -/
abbrev R (i : Fin network.size) : Router := network.routers[i]

/-- The block of the destination. -/
def block (p : Prefix) : Bool := decide (p = dst)

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Iface (dist i)

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

/-! ## Structural facts, unpacked -/

structure RF (v : Fin network.size) : Prop where
  index : (R v).index = v.val
  ext : (R v).externalPeers = #[]
  ann : (R v).announcements = #[]
  addp : (R v).addPathSessions = #[]
  ospf : (R v).ospf = none
  isis : (R v).isis = none
  ospfLinks : (R v).ospfLinks = #[]
  isisLinks : (R v).isisLinks = #[]
  statics : (R v).conditionalStatics = #[]
  gens : (R v).vrf.generatedRoutes = #[]
  ospfLocal : (R v).ospfLocal = #[]
  isisLocal1 : (R v).isisLocal1 = #[]
  isisLocal2 : (R v).isisLocal2 = #[]
  exportRib : (R v).config.exportBgpFromBgpRib = true
  keepsAdmin : (R v).config.keepsAdmin = true
  bgp : ∃ p, (R v).bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  baseFwd : ∀ c ∈ (R v).base, c.admin = 0 → c.nonForwarding = false
  baseDst : ∀ c ∈ (R v).base, c.network = dst → v.val = o ∧ c.protocol = .connected ∧
    c.bgp = none ∧ c.generated = false ∧ c.metric = 0 ∧ c.tag = -1 ∧ c.admin = 0 ∧
    c.nonRouting = false ∧ c.nextHop = .iface "GigabitEthernet1/0" none
  baseO : v.val = o → ∃ c ∈ (R v).base, c.network = dst ∧ c.admin = 0 ∧ c.metric = 0 ∧
    c.nonRouting = false
  dist0 : dist v.val = 0 ↔ v.val = o
  host : (R v).config.hostname = (configAt snapshot v.val).hostname
  unique : uniqueHost snapshot (configAt snapshot v.val).hostname = true

theorem rf (v : Fin network.size) : RF v := by
  have h := routers_ok v
  simp only [routerOkB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hext⟩, hann⟩, haddp⟩, hospf⟩, hisis⟩, hol⟩, hil⟩, hst⟩, hgen⟩, holoc⟩, hil1⟩, hil2⟩, hexp⟩, hka⟩, hbgp⟩, hfwd⟩, hdst⟩, hbo⟩, hd0⟩, hhost⟩, huniq⟩ := h
  refine ⟨hidx, hext, hann, haddp, hospf, hisis, hol, hil, hst, hgen, holoc, hil1, hil2, hexp, hka,
    ?_, ?_, ?_, ?_, ?_, hhost, huniq⟩
  · revert hbgp
    cases (R v).bgp with
    | none => simp
    | some p => simp [Array.isEmpty_iff]
  · intro c hc h0
    rcases hfwd c hc with h | h
    · exact absurd h0 h
    · exact h
  · intro c hc hn
    rcases hdst c hc with h | h
    · exact absurd hn h
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · intro ho
    rcases hbo with h | ⟨c, hc, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact absurd ho h
    · exact ⟨c, hc, h1, h2, h3, h4⟩
  · have := hd0
    revert this
    cases h1 : (dist v.val == 0) <;> cases h2 : (v.val == o) <;> simp_all


structure LF (v : Fin network.size) (l : BgpLink) : Prop where
  lt : l.sender < network.size
  ne : l.sender ≠ v.val
  addp : l.session.reverse.additionalPaths = false
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  admin : 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)
  conn : ∃ c ∈ (R v).base, c.network = Prefix.make l.session.remoteIp c.network.len ∧
    c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0
  uniq : ∀ l' ∈ (R v).bgpLinks, l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender

theorem lf (v : Fin network.size) {l : BgpLink} (hl : l ∈ (R v).bgpLinks) : LF v l := by
  have h := links_ok v l hl
  simp only [linkOkB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq,
    Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ⟨c, hc, ⟨⟨c1, c2⟩, c3⟩, c4⟩⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨c, hc, c1, c2, c3, c4⟩, fun l' hl' he => ?_⟩
  rcases h7 l' hl' with h | h
  · exact absurd he h
  · exact h

theorem snap_size : snapshot.configs.size = network.size := by native_decide

theorem cfg_mem (s : Snapshot) : ∀ (N : Network), N = Network.ofSnapshot s → ∀ i : Fin N.size,
    N.routers[i].config ∈ s.configs := by
  intro N hN i
  subst hN
  exact config_mem_of_ofSnapshot s i

theorem cfg_eq (v : Fin network.size) : (R v).config = configAt snapshot v.val := by
  have hmem := cfg_mem snapshot network (by unfold network; rfl) v
  have hj : v.val < snapshot.configs.size := by rw [snap_size]; exact v.isLt
  have hc : configAt snapshot v.val = snapshot.configs[v.val] := by
    rw [configAt_eq, getElem!_pos snapshot.configs v.val hj]
  rw [hc]
  exact config_eq_of_hostname snapshot hmem hj (hc ▸ (rf v).unique) (hc ▸ (rf v).host)

theorem states_lt (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, (R v).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network step_check v Y #[] (by simp)

/-! ## What one update is made of -/

theorem ospfStep_none {r : Router} (h : r.ospf = none) (X : Nat → RouterState) (old : RouterState) :
    r.ospfStep X old = .ok (#[], #[], #[], #[], #[]) := by
  unfold Router.ospfStep; simp [h, pure, Except.pure]

theorem isisStep_none {r : Router} (h : r.isis = none) (net : Array Router) (X : Nat → RouterState)
    (old : RouterState) : r.isisStep net X old = .ok (#[], #[], #[]) := by
  unfold Router.isisStep; simp [h, pure, Except.pure]

theorem activeStatics_none {r : Router} (h : r.conditionalStatics = #[]) (main : Rib) :
    r.activeStatics main = .ok #[] := by
  unfold Router.activeStatics; simp [h, Router.collect, pure, Except.pure]

theorem generated_none {r : Router} (h : r.vrf.generatedRoutes = #[]) (main : Array Route) :
    r.generated main = .ok #[] := by
  unfold Router.generated; simp [h, pure, Except.pure]

/-- One update of router `v`: its BGP candidates, the selection among them, and its main RIB. -/
theorem step_facts (v : Fin network.size) (Y : Fin network.size → RouterState) {st : RouterState}
    (h : (R v).step network.routers (network.states Y) #[] = .ok st) :
    ∃ p cands, (R v).bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      (R v).bgpCandidates network.routers p (network.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib ((R v).base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have F := rf v
  obtain ⟨p, hp, _, hmp⟩ := F.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, ho, hi, hb, hs, hg, _, _, hmain⟩ := step_parts h
  have hold : network.states Y (R v).index = Y v := by
    rw [F.index, states_lt Y v.isLt]
  rw [hold] at ho hi hb hs hg
  rw [ospfStep_none F.ospf] at ho
  rw [isisStep_none F.isis] at hi
  rw [activeStatics_none F.statics] at hs
  rw [generated_none F.gens] at hg
  cases ho; cases hi; cases hs; cases hg
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hb
  refine ⟨p, cands, hp, hmp, hc, hsel, ?_⟩
  rw [hmain, hp]
  simp [exposed, hmp]


/-! ## The link conditions, for one link -/

theorem mem_table {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    {s : LinkSpec Label}
    (hs : s ∈ ([⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 0)⟩] ++
      (if dist l.sender == 0 then [⟨l.sender, v.val, l.session, true, (dist l.sender, dist v.val, 3)⟩]
        else []) ++
      (if dist v.val == dist l.sender + 1 then
        [⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 1)⟩] ++
          (if dist l.sender == 0 then
            [⟨l.sender, v.val, l.session, true, (dist l.sender, dist v.val, 4)⟩] else [])
       else []))) : s ∈ table.links := by
  simp only [table, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, v.isLt, ?_⟩
  unfold linksOf
  rw [Array.getElem?_eq_getElem v.isLt]
  simp only [List.mem_flatMap]
  exact ⟨l, Array.mem_toList_iff.mpr hl, hs⟩

theorem mem_tableDel {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (hd : dist v.val = dist l.sender + 1) :
    (⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 2)⟩ : LinkSpec Label) ∈
      tableDel.links := by
  simp only [tableDel, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, v.isLt, ?_⟩
  unfold delOf
  rw [Array.getElem?_eq_getElem v.isLt]
  simp only [List.mem_filterMap]
  exact ⟨l, Array.mem_toList_iff.mpr hl, by simp [hd]⟩

/-- Kind `0`: what a link carries fits the receiver's interface. -/
theorem vc0 {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) (x : Route)
    (hx : x.network = dst) (hpre : if dist l.sender = 0 then Orig x else IfaceD (dist l.sender) x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∀ z, o = some z → if dist v.val = 0 then False else
        IfaceD (dist v.val) z ∧ z.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp))
      (fun _ => True) := by
  have hs := mem_table hl (s := ⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 0)⟩) (by simp)
  exact linkVcs _ hs x (fun _ h => by cases h; exact hx) hpre

/-- Kind `3`: the same for the main-RIB routes of `edge0_0`. -/
theorem vc3 {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (h0 : dist l.sender = 0) (x : Route) (hx : x.network = dst) (hg : x.generated = false) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∀ z, o = some z → if dist v.val = 0 then False else
        IfaceD (dist v.val) z ∧ z.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp))
      (fun _ => True) := by
  have hs := mem_table hl (s := ⟨l.sender, v.val, l.session, true, (dist l.sender, dist v.val, 3)⟩) (by simp [h0])
  exact linkVcs _ hs x (fun _ h => by cases h; exact hx) hg

/-- Kind `1`: along a shortest path, the selected routes stay selected ones. -/
theorem vc1 {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (hd : dist v.val = dist l.sender + 1) (x : Route) (hx : x.network = dst)
    (hpre : if dist l.sender = 0 then Orig x else SelD (dist l.sender) x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∀ z, o = some z → SelD (dist v.val) z) (fun _ => True) := by
  have hs := mem_table hl (s := ⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 1)⟩) (by simp [hd])
  exact linkVcs _ hs x (fun _ h => by cases h; exact hx) hpre

/-- Kind `4`: the same for the main-RIB routes of `edge0_0`. -/
theorem vc4 {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (hd : dist v.val = dist l.sender + 1) (h0 : dist l.sender = 0) (x : Route)
    (hx : x.network = dst) (hg : x.generated = false) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∀ z, o = some z → SelD (dist v.val) z) (fun _ => True) := by
  have hs := mem_table hl (s := ⟨l.sender, v.val, l.session, true, (dist l.sender, dist v.val, 4)⟩) (by simp [hd, h0])
  exact linkVcs _ hs x (fun _ h => by cases h; exact hx) hg

/-- Kind `2`: along a shortest path, a selected route gets through. -/
theorem vc2 {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (hd : dist v.val = dist l.sender + 1) (x : Route) (hx : x.network = dst)
    (hpre : if dist l.sender = 0 then Orig x else SelD (dist l.sender) x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∃ z, o = some z ∧ SelD (dist v.val) z ∧ z.nextHop = .ip l.session.remoteIp)
      (fun _ => True) :=
  delVcs _ (mem_tableDel hl hd) x (fun _ h => by cases h; exact hx) hpre


/-! ## Origination at `edge0_0` -/

literal_def p0 : BgpProcess := (network.routers[o]!.bgp).get!

theorem bgp_o' : (network.routers[o]?).map (·.bgp) = some (some p0) := by native_decide

theorem bgp_o (h : o < network.size) : (R ⟨o, h⟩).bgp = some p0 := by
  have := bgp_o'
  rw [Array.getElem?_eq_getElem h] at this
  simpa using this

theorem p0_policies : p0.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p0.independentNetworkPolicy = none := by native_decide

/-- Redistributing a route without BGP attributes gives an originated route. -/
theorem vcOrig (pol : RoutingPolicy)
    (hpol : (configAt snapshot o).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some pol) (x : Route) (hn : x.network = dst) (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt snapshot o) p0 pol .redistribute x) True
      (fun o => ∀ z, o = some z → Orig z) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Orig, p0]

/-- Redistributing `edge0_0`'s connected route for the destination originates a route. -/
theorem vcOrigSome (pol : RoutingPolicy)
    (hpol : (configAt snapshot o).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some pol) (x : Route) (hn : x.network = dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) (hm : x.metric = 0) (ht : x.tag = -1)
    (hnh : x.nextHop = .iface "GigabitEthernet1/0" none) :
    Triple (Bgp.redistribute (configAt snapshot o) p0 pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Orig z) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨net, nh, proto, adm, met, tg, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩ := x
  simp only at hn hb hg hp hm ht hnh
  subst hn hb hg hp hm ht hnh
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Orig, p0, dst, Route.isBgpRoute,
    Option.isSome_none]

end FatTree.Plain.K20.Trial
