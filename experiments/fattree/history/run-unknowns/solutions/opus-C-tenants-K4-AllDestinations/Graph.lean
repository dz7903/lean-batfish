import experiments.fattree.runs.trial.Main

/-!
# The CB-graph of one destination: its verification conditions

From the checks by computation (`netCheck`, `polCheck`, `bridgeCheck`, `Dest.check`) and the
facts proved by the solver (`Facts`), the conditions of `SystemCBGraph` on one router's update.
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt
open LeanBatfish.Reasoning Std.WP IndexedCBGraph

/-! ## What the checks say -/

theorem getElem!_fin (v : Fin network.size) : network.routers[v.val]! = network.routers[v] :=
  getElem!_pos network.routers v.val v.isLt

/-- The facts of `routerB` about router `v`. -/
structure RF (v : Fin network.size) : Prop where
  index : network.routers[v].index = v.val
  addPath : network.routers[v].addPathSessions = #[]
  ann : network.routers[v].announcements = #[]
  statics : network.routers[v].conditionalStatics = #[]
  gens : network.routers[v].vrf.generatedRoutes = #[]
  ospfLocal : network.routers[v].ospfLocal = #[]
  isis1 : network.routers[v].isisLocal1 = #[]
  isis2 : network.routers[v].isisLocal2 = #[]
  ospf : network.routers[v].ospf = none
  isis : network.routers[v].isis = none
  ext : network.routers[v].externalPeers = #[]
  ospfLinks : network.routers[v].ospfLinks = #[]
  isisLinks : network.routers[v].isisLinks = #[]
  bgp : ∃ p, network.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
    p.independentNetworkPolicy = none ∧ network.routers[v].config.exportBgpFromBgpRib = true
  links : ∀ l ∈ network.routers[v].bgpLinks, l.sender < network.size ∧ l.sender ≠ v.val ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    coversB network.routers[v] l.session.remoteIp = true

theorem rf (hN : netCheck = true) (v : Fin network.size) : RF v := by
  have h : routerB v.val = true := by
    simp only [netCheck, List.all_eq_true, List.mem_range] at hN
    exact hN v v.isLt
  simp only [routerB, getElem!_fin] at h
  revert h
  cases hb : network.routers[v].bgp with
  | none => simp
  | some p =>
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
      Array.all_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      and_imp]
    intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨p, hb, h14, h15, h16⟩, ?_⟩
    intro l hl
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h17 l hl
    exact ⟨a, b, c, d, e, f⟩

/-- The facts of `polCheck` about router `v`. -/
theorem pc (hP : polCheck = true) (v : Fin network.size) :
    (∀ np ∈ network.routers[v].config.routingPolicies, badPolicy v np.1 = true ∨
      Policy.callOk network.routers[v].config (Policy.defaultNames network.routers[v].config)
        policyFuel false np.2 = true) ∧
    ∀ l ∈ network.routers[v].bgpLinks,
      ((network.routers[l.sender]!).config.routingPolicies.find?
        l.session.reverse.localEnd.af.exportPolicy).isSome = true ∧
      (network.routers[l.sender]!).config.exportBgpFromBgpRib = true := by
  simp only [polCheck, List.all_eq_true, List.mem_range] at hP
  have h := hP v v.isLt
  simp only [getElem!_fin, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true] at h
  exact ⟨fun np hnp => h.1 np hnp, fun l hl => h.2 l hl⟩

/-- The routers' configurations are the snapshot's. -/
theorem cfg_eq (hB : bridgeCheck = true) (i : Fin network.size) :
    network.routers[i].config = snapshot.configs[i.val]! := by
  simp only [bridgeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hB
  obtain ⟨hsz, h⟩ := hB
  have hj : i.val < snapshot.configs.size := by rw [hsz]; exact i.isLt
  have hi := h i i.isLt
  rw [getElem!_pos snapshot.configs i.val hj] at hi ⊢
  rw [getElem!_fin] at hi
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) hj hi.1 hi.2

theorem bad3 (ctx : Policy.Context) (out : Route) (h : ctx.config = snapshot.configs[3]!) :
    Policy.Ok (Policy.process ctx
      (NameMap.find? snapshot.configs[3]!.routingPolicies "FROM-CORE3").get! out) := by
  rcases ctx with ⟨config, original, direction, uoa, session, ok⟩
  simp only at h; subst h
  simp only [LeanBatfish.Smt.reduceClosed, Option.get!_some]
  simp only [transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed, eval_acl_pair]
  repeat' split
  all_goals exact Policy.ok_pure _

theorem bad8 (ctx : Policy.Context) (out : Route) (h : ctx.config = snapshot.configs[8]!) :
    Policy.Ok (Policy.process ctx
      (NameMap.find? snapshot.configs[8]!.routingPolicies "FROM-AGGR1_0").get! out) := by
  rcases ctx with ⟨config, original, direction, uoa, session, ok⟩
  simp only at h; subst h
  simp only [LeanBatfish.Smt.reduceClosed, Option.get!_some]
  simp only [transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed, eval_acl_pair]
  repeat' split
  all_goals exact Policy.ok_pure _

theorem polOk_at (hP : polCheck = true) (hB : bridgeCheck = true) (v : Fin network.size) :
    PolOk network.routers[v].config := by
  intro name p hp ctx out hctx
  have hp' := hp
  simp only [NameMap.find?, Option.map_eq_some_iff] at hp'
  obtain ⟨⟨n, p'⟩, hfind, rfl⟩ := hp'
  have hn : n = name := by simpa using Array.find?_some hfind
  subst hn
  rcases (pc hP v).1 _ (Array.mem_of_find?_eq_some hfind) with hbad | hok
  · simp only [badPolicy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
    have hc := cfg_eq hB v
    rcases hbad with ⟨hv, hname⟩ | ⟨hv, hname⟩
    · have hv' : v.val = 3 := hv
      rw [hc, hv'] at hp hctx
      subst hname
      have : p' = (NameMap.find? snapshot.configs[3]!.routingPolicies "FROM-CORE3").get! := by
        rw [hp]; rfl
      rw [this]
      exact bad3 ctx out hctx
    · have hv' : v.val = 8 := hv
      rw [hc, hv'] at hp hctx
      subst hname
      have : p' = (NameMap.find? snapshot.configs[8]!.routingPolicies "FROM-AGGR1_0").get! := by
        rw [hp]; rfl
      rw [this]
      exact bad8 ctx out hctx
  · have h2 : Policy.callOk ctx.config (Policy.defaultNames network.routers[v].config) policyFuel
        false p' = true := by rw [hctx]; exact hok
    exact Policy.process_ok h2

/-- **Updates never fail.** -/
theorem step_ok_at (hN : netCheck = true) (hP : polCheck = true) (hB : bridgeCheck = true)
    (v : Fin network.size) (Y : network.system.States) (x : Input) (hx : x = #[]) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  have hr := rf hN v
  have hok : RouterOk' network.routers network.routers[v] := by
    obtain ⟨p, hp, hagg, _, _⟩ := hr.bgp
    refine ⟨polOk_at hP hB v, hr.ospf, hr.isis, ?_, hr.ann, ?_, hr.statics, hr.gens, hr.addPath⟩
    · intro l hl
      obtain ⟨hlt, _, hap, _, hgen, _⟩ := hr.links l hl
      obtain ⟨hdef, hrib⟩ := (pc hP v).2 l hl
      rw [getElem!_pos network.routers l.sender hlt] at hdef hrib
      refine ⟨network.routers[l.sender], getElem?_pos network.routers l.sender hlt, ?_⟩
      exact ⟨polOk_at hP hB ⟨l.sender, hlt⟩, hdef, hap, hrib, hgen⟩
    · intro p' hp'
      rw [hp] at hp'
      cases hp'
      exact hagg
  obtain ⟨st, hst⟩ := step_ok' hok (network.states Y) (input := x) (by simp [hx])
  refine ⟨st, hst, ?_⟩
  show network.routers[v].update network.routers (network.states Y) x = st
  unfold Router.update
  rw [hst]

/-! ## Small facts -/

theorem triple_weaken' {α : Type} {x : EvalM α} {Q R : α → Prop} {E F : String → Prop}
    (ht : Triple x True Q E) (hQ : ∀ a, Q a → R a) (hE : ∀ m, E m → F m) : Triple x True R F := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQ a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

theorem triple_result {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) {a : α} (h : x = .ok a) : Q a := by
  subst h; exact Triple.iff.mp ht trivial

theorem role_origin {D : Dest} {v : Nat} : D.role v = .origin ↔ v = D.origin := by
  unfold Dest.role
  constructor
  · intro h
    split at h
    · assumption
    · split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · split at h <;> cases h
  · intro h; simp [h]

theorem pp_pb {D : Dest} {v : Nat} (hv : v ≠ D.origin) {r : Route} (h : PP D v r) :
    PB D (D.role v) r := by
  unfold PP at h
  cases hr : D.role v with
  | origin => exact absurd (role_origin.mp hr) hv
  | _ => rw [hr] at h; exact h

theorem pb_isBgp {D : Dest} {role : Role} {r : Route} (h : PB D role r) : r.isBgpRoute = true := by
  cases role <;> simp only [PB, Learned] at h <;>
    first
      | (obtain ⟨⟨a, hb, hg, -⟩, -⟩ := h; simp [Route.isBgpRoute, hb, hg])
      | (obtain ⟨a, hb, hg, -⟩ := h; simp [Route.isBgpRoute, hb, hg])

theorem nonBgp_isBgp {r : Route} (h : NonBgp r) : r.isBgpRoute = false := by
  simp [Route.isBgpRoute, h.1]

/-- A route of the origin's interface that is not its connected route is a BGP route of it. -/
theorem pp_cases {D : Dest} {v : Nat} {r : Route} (h : PP D v r) :
    PB D (D.role v) r ∨ (v = D.origin ∧ NonBgp r) := by
  by_cases hv : v = D.origin
  · have hr : D.role v = .origin := role_origin.mpr hv
    unfold PP at h; rw [hr] at h
    rcases h with h | h
    · exact Or.inr ⟨hv, h⟩
    · exact Or.inl (hr ▸ h)
  · exact Or.inl (pp_pb hv h)

def Inv (D : Dest) (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP (blk D) (PP D v.val) X

theorem keeps_states (D : Dest) (Y : Fin network.size → RouterState) (hY : ∀ w, Inv D w (Y w)) (k : Nat) :
    KeepsBlockP (blk D) (PP D k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem inBlock_iff {D : Dest} {r : Route} : InBlock (blk D) r ↔ r.network = D.d := by
  simp [InBlock, blk]

/-! ## The links' conditions, from the table -/

theorem row_mem (D : Dest) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hsp : special.contains (l.sender, v.val) = false) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := false
       label := D.lab l.sender v.val false } : LinkSpec Lab) ∈ D.table.links := by
  show _ ∈ D.links
  simp only [Dest.links, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, v.isLt, l, ?_, ?_⟩
  · rw [getElem!_fin]; exact Array.mem_toList_iff.mpr hl
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, true_or]

theorem mainRow_mem (D : Dest) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (ho : l.sender = D.origin) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := true
       label := D.lab l.sender v.val true } : LinkSpec Lab) ∈ D.table.links := by
  show _ ∈ D.links
  simp only [Dest.links, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, v.isLt, l, ?_, ?_⟩
  · rw [getElem!_fin]; exact Array.mem_toList_iff.mpr hl
  · simp [ho]

/-- What a link of the table carries of the sender's routes for the destination: routes of the
receiver's interface. -/
theorem row_triple {D : Dest} (hF : Facts D) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hsp : special.contains (l.sender, v.val) = false)
    {x : Route} (hx : x.network = D.d) (hpb : PB D (D.role l.sender) x) :
    Triple (transfer (network.routers[l.sender]!).config (network.routers[v.val]!).config
      l.session x) True (fun o => ∀ z, o = some z → PP D v.val z) (fun _ => True) := by
  have h := hF.vc _ (row_mem D v hl hsp) x (fun p hp => by cases hp; exact hx) hpb
  refine triple_weaken' h ?_ (fun _ _ => trivial)
  intro o ho z hz
  show PR D (D.role v.val) z
  simp only [Dest.table, Post, Dest.lab] at ho
  by_cases hd : D.deliver l.sender v.val = true
  · simp only [hd, ↓reduceIte] at ho
    obtain ⟨z', hz', -, hp⟩ := ho
    rw [hz] at hz'; cases hz'; exact hp
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at ho
    exact ho z hz

/-- What a delivering link of the table carries of the sender's routes for the destination. -/
theorem row_deliver {D : Dest} (hF : Facts D) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hd : D.deliver l.sender v.val = true)
    {x : Route} (hx : x.network = D.d) (hpb : PB D (D.role l.sender) x) :
    ∃ e, Bgp.exportRoute (network.routers[l.sender]!).config l.session.reverse x = .ok (some e) ∧
      ∃ z, Bgp.importRoute (network.routers[v.val]!).config l.session e = .ok (some z) ∧
        z.nextHop = .ip l.session.remoteIp := by
  have hsp : special.contains (l.sender, v.val) = false := by
    simp only [Dest.deliver, Bool.and_eq_true, Bool.not_eq_true'] at hd
    exact hd.2
  have h := hF.vc _ (row_mem D v hl hsp) x (fun p hp => by cases hp; exact hx) hpb
  have h' : Triple (transfer (network.routers[l.sender]!).config (network.routers[v.val]!).config
      l.session x) True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp)
      (fun _ => False) := by
    refine triple_weaken' h ?_ ?_
    · intro o ho
      simp only [Dest.table, Post, Dest.lab, hd, ↓reduceIte] at ho
      obtain ⟨z, hz, hn, -⟩ := ho
      exact ⟨z, hz, hn⟩
    · intro m hm
      simp only [Dest.table, Err, Dest.lab, hd] at hm
      cases hm
  exact through_of_triple h'

/-! ## The invariant -/

theorem dcheck_parts {D : Dest} (hC : D.check = true) :
    D.origin < network.size ∧
    (∀ v < network.size, ∀ y ∈ (network.routers[v]!).base, y.network = D.d →
      v = D.origin ∧ NonBgp y) ∧
    (∃ y ∈ (network.routers[D.origin]!).base, y.network = D.d ∧ y.nonRouting = false ∧
      y.admin = 0 ∧ y.metric = 0 ∧ NonBgp y) ∧
    (network.routers[D.origin]!).bgp.map (·.redistributionPolicy) =
      some (some "~BGP_REDISTRIBUTION_POLICY:default~") ∧
    ((network.routers[D.origin]!).config.routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true ∧
    (∀ v : Fin network.size, FatTree.IsEdge network v → connected D.roots D.edges v true = true) := by
  simp only [Dest.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true', List.mem_finRange, true_implies] at hC
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h4'⟩, h5⟩ := hC
  refine ⟨h1, ?_, ?_, h4, h4', ?_⟩
  · intro v hv y hy hn
    rcases h2 v hv y hy with h | h
    · exact absurd hn h
    · obtain ⟨⟨⟨hvo, hb⟩, hg⟩, hp⟩ := h
      exact ⟨hvo, hb, hg, hp⟩
  · obtain ⟨y, hy, ⟨⟨⟨⟨⟨⟨hn, hnr⟩, ha⟩, hm⟩, hb⟩, hg⟩, hp⟩⟩ := h3
    exact ⟨y, hy, hn, hnr, ha, hm, hb, hg, hp⟩
  · intro v hv
    rcases h5 v with h | h
    · exact absurd hv (by simpa [FatTree.IsEdge] using h)
    · exact h

section
variable {D : Dest} (hN : netCheck = true) (hP : polCheck = true) (hB : bridgeCheck = true)
  (hC : D.check = true) (hF : Facts D)
include hN hC hF

theorem blockRouter (v : Fin network.size) :
    BlockRouterP network (blk D) (PP D) (fun _ _ _ => False) network.routers[v] := by
  have hr := rf hN v
  obtain ⟨hor, hbase, -, hred, -, -⟩ := dcheck_parts hC
  obtain ⟨p, hp, hagg, hind, hrib⟩ := hr.bgp
  refine ⟨?_, by rw [hr.statics]; simp, by rw [hr.gens]; simp, by rw [hr.ospfLocal]; simp,
    by rw [hr.isis1]; simp, by rw [hr.isis2]; simp, by unfold OspfOwnP; rw [hr.ospf]; simp,
    by unfold IsisOwnP; rw [hr.isis]; simp, ?_⟩
  · -- The base routes: only the origin's connected route is for the destination.
    intro y hy hin
    rw [hr.index]
    have hy' : y ∈ (network.routers[v.val]!).base := by rw [getElem!_fin]; exact hy
    obtain ⟨hvo, hnb⟩ := hbase v.val v.isLt y hy' (inBlock_iff.mp hin)
    show PR D (D.role v.val) y
    rw [role_origin.mpr hvo]
    exact Or.inl hnb
  refine ⟨by rw [hr.ann]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p' hp'; rw [hp] at hp'; cases hp'; simp [hagg]
  · -- Origination: only the origin's connected route is redistributed.
    intro p' hp' name mech hmem pol hpol x hx hin
    rw [hp] at hp'; cases hp'
    rw [hr.index] at hx ⊢
    intro y hy
    simp only [bgpOrigination, hrib, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases pp_cases hx with hpb | ⟨hvo, hnb⟩
      · rw [redistribute_bgp (pb_isBgp hpb)] at hy; cases hy
      · have hv : v.val = D.origin := hvo
        have hname : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
          rw [← getElem!_fin, hv] at hp
          rw [hp] at hred; simpa using hred
        rw [hname] at hpol
        simp only [Option.bind_some] at hpol
        have hc : network.routers[v].config = (network.routers[D.origin]!).config := by
          rw [← getElem!_fin, hv]
        rw [hc] at hpol hy
        have ht := hF.orig p pol hpol x hnb (inBlock_iff.mp hin)
        obtain ⟨z, hz, hpz⟩ := triple_result ht hy
        have hyz : y = z := Option.some.inj hz
        subst hyz
        intro _
        show PR D (D.role v.val) y
        rw [role_origin.mpr hv]
        exact Or.inr hpz
    · rw [hind] at hpol; cases hpol
  · intro ip s hmem; rw [hr.ext] at hmem; simp at hmem
  · intro l hl k _; exact (hr.links l hl).2.2.1
  · intro l hl k _; simp [(hr.links l hl).2.2.2.2.1]
  · -- What neighbors send.
    intro l hl k hk x hx hin
    obtain ⟨hlt, hne, -⟩ := hr.links l hl
    have hk' : k = network.routers[l.sender]! := by
      rw [getElem!_pos network.routers l.sender hlt]
      rw [getElem?_pos network.routers l.sender hlt] at hk
      cases hk; rfl
    have hcu : k.config = (network.routers[l.sender]!).config := by rw [hk']
    have hcv : network.routers[v].config = (network.routers[v.val]!).config := by
      rw [getElem!_fin]
    rw [hr.index, hcv]
    have hnet := inBlock_iff.mp hin
    by_cases hsp : special.contains (l.sender, v.val) = true
    · have hso : l.sender ≠ D.origin := by
        intro h
        simp [special] at hsp
        have : D.origin ≥ 12 := by unfold Dest.origin; omega
        omega
      have hpb := pp_pb hso hx
      have hl' : l ∈ (network.routers[v.val]!).bgpLinks := by rw [getElem!_fin]; exact hl
      refine sendFitsP_of_main hcu (hF.spec v.val l hl' hsp x hnet hpb) ?_
      intro hnb; rw [pb_isBgp hpb] at hnb; cases hnb
    · have hsp' : special.contains (l.sender, v.val) = false := by simpa using hsp
      rcases pp_cases hx with hpb | ⟨hvo, hnb⟩
      · refine sendFitsP_of_main hcu (row_triple hF v hl hsp' hnet hpb) ?_
        intro hnb; rw [pb_isBgp hpb] at hnb; cases hnb
      · refine sendFitsP_of_main hcu (triple_bgp_none hnb.1) ?_
        intro _
        refine ⟨hnb.2.1, ?_⟩
        have h := hF.vc _ (mainRow_mem D v hl hvo) x (fun p hp => by cases hp; exact hnet)
          (by simp only [Dest.table, Pre, Dest.lab, ↓reduceIte]; exact hnb)
        refine triple_weaken' h ?_ (fun _ _ => trivial)
        intro o ho z hz
        simp only [Dest.table, Post, Dest.lab, Bool.false_eq_true, ↓reduceIte] at ho
        exact ho z hz

include hP hB in
theorem inv_update' (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w, Inv D w (Y w)) : Inv D v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok_at hN hP hB v Y x hx
  rw [heq]
  have h := step_blockP (M := fun _ _ _ => False) hst (blockRouter hN hC hF v)
    (keeps_states D Y hY _) (by intro a ha; rw [hx] at ha; simp at ha)
    (fun l _ => keeps_states D Y hY _) (fun l _ => keeps_states D Y hY _)
    (fun l _ => keeps_states D Y hY _)
  rw [(rf hN v).index] at h
  exact h

end

/-! ## Selection -/

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    y.protocol ≠ .connected := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    have hp := Policy.process_protocol ho
    split at h <;> simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq,
      reduceCtorEq] at h
    subst h; rw [hp]; simp [Bgp.fromMainRib]

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    split at h
    · simp [pure, Except.pure] at h
    · cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hn] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h; split <;> simp
        · obtain ⟨o, ho, h⟩ := bind_ok h
          have hp := Policy.process_protocol ho
          split at h <;> simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq,
            reduceCtorEq] at h
          subst h; rw [hp]; split <;> simp

/-- The candidates of a router's BGP RIB are not connected routes. -/
theorem cand_protocol {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {cands : Array Route}
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    (h : r.bgpCandidates network.routers p X old oldMain #[] = .ok cands) :
    ∀ c ∈ cands, c.protocol ≠ .connected := by
  intro c hc
  rcases bgpCandidates_from h hc with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ |
    ⟨l, _, k, _, xs, _, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hcy⟩
  · exact redistribute_protocol hx
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hx
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys c hcy
    rw [hagg] at ha; simp at ha

/-- The candidates include a route of each prefix the router redistributes. -/
theorem originated_mem {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates network.routers p X old oldMain input = .ok cands)
    {pol : RoutingPolicy} (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzz : z ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hmem hzs hzz
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hzo
  obtain ⟨c, hc, hcs⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) :
      y ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hcs
  simp only [sourceKey] at this
  rw [this, hyn]

section
variable {D : Dest} (hN : netCheck = true)
include hN

/-- An update whose candidates include a route for the destination selects one. -/
theorem dst_of_cands (v : Fin network.size) (Y : Fin network.size → RouterState) (st : RouterState)
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    (hc : ∀ p cands, network.routers[v].bgp = some p →
      network.routers[v].bgpCandidates network.routers p (network.states Y)
        (network.states Y network.routers[v].index)
        (Rib.ofRoutes (network.states Y network.routers[v].index).main) #[] = .ok cands →
      ∃ c ∈ cands, c.network = D.d) : DstQ D st := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, hagg, -, -⟩ := (rf hN v).bgp
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hc, hcn⟩ := hc p cands hp hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hc
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd heq
    simp only at this
    rw [this]; exact hb
  exact ⟨b, hb', hbn.trans hcn, cand_protocol (rf hN v).ann hagg hcands b
    (mem_selectBgp (Or.inr hb))⟩

variable (hP : polCheck = true) (hB : bridgeCheck = true)
include hP hB

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) : ConnQ v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok_at hN hP hB v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun y hy _ _ _ =>
    Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hy))))⟩

variable (hC : D.check = true) (hF : Facts D)
include hC hF

/-- **A CB-edge**: over a delivering link, once the sender selects a route for the destination
and the receiver's main RIB holds its connected routes, the receiver selects a route for it. -/
theorem edge_update' (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlt : l.sender < network.size) (hd : D.deliver l.sender v.val = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w, Inv D w (Y w)) (hsrc : DstQ D (Y ⟨l.sender, hlt⟩)) (hown : ConnQ v (Y v)) :
    DstQ D (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok_at hN hP hB v Y x hx
  rw [heq]
  subst hx
  have hr := rf hN v
  obtain ⟨_, _, hap, hadv, _, hcov⟩ := hr.links l hl
  refine dst_of_cands hN v Y st hst fun p cands hp hcands => ?_
  obtain ⟨r, hr0, hrn, hrp⟩ := hsrc
  -- The sender's route is of its interface, and not its connected route.
  have hfit := (Every.ofKeepsP (hY ⟨l.sender, hlt⟩)).2.2.1 r hr0 (inBlock_iff.mpr hrn)
  have hpb : PB D (D.role l.sender) r := by
    rcases pp_cases hfit with h | ⟨_, h⟩
    · exact h
    · exact absurd h.2.2 hrp
  obtain ⟨e, he, z, hz, hzn⟩ := row_deliver hF v hl hd hrn hpb
  have hk : network.routers[l.sender]? = some network.routers[l.sender] :=
    getElem?_pos network.routers l.sender hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pk, hpk, -⟩ := (rf hN ⟨l.sender, hlt⟩).bgp
  have hsk : network.states Y l.sender = Y ⟨l.sender, hlt⟩ := by simp [Network.states, hlt]
  rw [getElem!_pos network.routers l.sender hlt] at he
  have hex : e ∈ xs := exports_mem_inactive hxs hpk hap hadv (by rw [hsk]; exact hr0) he
  rw [getElem!_fin] at hz
  -- The next hop resolves: the receiver's main RIB holds the connected route of the link.
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    rw [hr.index]
    have hsv : network.states Y v.val = Y v := by simp [Network.states, v.isLt]
    rw [hsv]
    obtain ⟨rs, hrs, hall⟩ := hown
    simp only [coversB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.any_eq_true, List.mem_range] at hcov
    obtain ⟨y, hy, ⟨⟨⟨⟨hnr, ha⟩, hm⟩, hnf⟩, len, hlen, hnet⟩⟩ := hcov
    have hl33 : len < 33 := hlen
    simp only [hl33, ↓reduceDIte, beq_iff_eq] at hnet
    have hym : y ∈ mainRib rs := mem_mainRib_of_zero (hall y hy hnr ha hm) hnr ha hm
    unfold resolvedIn
    rw [hzn, hrs]
    simp only [Bool.or_eq_true]
    exact Or.inr (resolvable_mainRib hym hnf hl33 hnet)
  obtain ⟨c, hc, hcs⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz hres
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hcs
  simp only [sourceKey] at this
  rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrn]

/-- **The CB-root of the origin**: once its main RIB holds its connected routes, the origin
selects a route for the destination, its own. -/
theorem root_origin' (Y : Fin network.size → RouterState) (x : Input) (hx : x = #[])
    (hown : ConnQ D.originFin (Y D.originFin)) :
    DstQ D (network.system.update D.originFin Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok_at hN hP hB D.originFin Y x hx
  rw [heq]
  subst hx
  obtain ⟨hor, -, ⟨yd, hyd, hydn, hnr, ha, hm, hnb⟩, hred, hpol, -⟩ := dcheck_parts hC
  have hov : D.originFin.val = D.origin := by simp [Dest.originFin, hor]
  have hro : network.routers[D.originFin] = network.routers[D.origin]! := by
    rw [← getElem!_fin, hov]
  refine dst_of_cands hN D.originFin Y st hst fun p cands hp hcands => ?_
  rw [hro] at hp
  have hname : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
    rw [hp] at hred; simpa using hred
  obtain ⟨pol, hpol'⟩ := Option.isSome_iff_exists.mp hpol
  obtain ⟨rs, hrs, hall⟩ := hown
  rw [hro] at hall
  have hym : yd ∈ (network.states Y network.routers[D.originFin].index).main := by
    rw [(rf hN D.originFin).index]
    have : network.states Y D.originFin.val = Y D.originFin := by
      simp [Network.states, D.originFin.isLt]
    rw [this, hrs]
    exact mem_mainRib_of_zero (hall yd hyd hnr ha hm) hnr ha hm
  have ht := hF.orig p pol hpol' yd hnb hydn
  obtain ⟨o, ho, z, rfl, _⟩ := of_triple_ok ht
  have hb : p.redistributionPolicy.bind network.routers[D.originFin].config.routingPolicies.find? =
      some pol := by
    rw [hname, hro]; simpa using hpol'
  rw [← hro] at ho
  obtain ⟨c, hc, hcn⟩ := originated_mem hcands hb hym ho
  exact ⟨c, hc, hcn.trans ((redistribute_network ho).trans hydn)⟩

end

end FatTree.Tenants.K4.Sol
