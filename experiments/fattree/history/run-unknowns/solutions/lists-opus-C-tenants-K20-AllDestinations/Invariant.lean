import experiments.fattree.runs.trial.Tables

/-!
# The invariant of the CB-graph, for the destination `d`

Every router keeps the block of `d` in its interface (`KeepsBlockP` with `Pv`), and every route
it holds is usable for forwarding (`AllFwd`). The conditions about routes are the link
conditions of `keepTable` (by the solver) and the origination conditions of the edge routers
(by the solver); everything else is a check on the configurations that mentions no route.
-/

set_option maxRecDepth 100000

namespace FatTree.Tenants.K20.Sol


open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The block of the destination `d`. -/
def blk (d : Prefix) : Prefix → Bool := fun n => n == d

/-- A main-RIB route of `edge<p>_<x>` for its server subnet: its connected route. -/
def NonBgpE (p x : Nat) (U : List Nat) (r : Route) : Prop :=
  r.bgp = none ∧ r.generated = false ∧ r.protocol = .connected ∧ r.network = serverSubnet p x ∧
  OwnE U r.network ∧ OwnerIs p x r.network ∧ OwnerAS (edgeAS p x) r.network ∧ AggrOKs p r.network

/-- The interface of router `u`: the routes it may hold for the destination. -/
def Pv (u : Nat) (r : Route) : Prop :=
  match sLabel u with
  | (0, p, x, U) => BgpP (AE p x U) r ∨ NonBgpE p x U r
  | l => BgpP (SAttr l) r

/-- Nothing comes from outside the network. -/
def NoMenu (_ : Nat) (_ : Ip) (_ : Route) : Prop := False

/-- The invariant. -/
def Inv (d : Prefix) (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP (blk d) (Pv v) X ∧ AllFwd X

/-! ## Checks on the configurations -/

/-- What a router's update needs of the router itself, besides the conditions on routes. -/
def routerShapeB (i : Nat) (r : Router) : Bool :=
  r.index == i && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.announcements.isEmpty && r.externalPeers.isEmpty && fwdRouterB r &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.bgpLinks.all fun l => l.sender < 500 && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    l.session.reverse.advertiseInactive

/-- The base routes for a server subnet are the connected routes of its owner. -/
def baseB (i : Nat) (r : Router) : Bool :=
  r.base.all fun y => (List.range 200).all fun k =>
    y.network != serverSubnet (k / 10) (k % 10) ||
      (sLabel i == (0, k / 10, k % 10, edgeTenantsTable[k]!) && y.bgp.isNone && !y.generated &&
        y.protocol == .connected)

def networkB : Bool :=
  network.size == 500 && network.stepCheck &&
  (List.range 500).all fun i => routerShapeB i network.routers[i]! && baseB i network.routers[i]!

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The main-RIB routes the edge routers export directly (`transferMain`), for `SendFitsP`. -/
def KPreMain (l : KLabel) (r : Route) : Prop :=
  match l.1 with
  | (0, p, x, U) => NonBgpE p x U r
  | _ => False

def keepMainTable : LinkTable KLabel where
  net := none
  cfg := routerConfig
  links := (allLinks.filter fun (_, l) => (sLabel l.sender).1 == 0).map fun (v, l) =>
    { sender := l.sender, receiver := v, session := l.session, main := true,
      label := kLabel l.sender v }
  Pre := KPreMain
  Post := KPost
  Err := fun _ _ => True

/-- What the solver proves about routes. -/
structure VCs : Prop where
  keep : ∀ l ∈ keepTable.links, keepTable.Vc l
  keepMain : ∀ l ∈ keepMainTable.links, keepMainTable.Vc l
  deliver : ∀ l ∈ deliverTable.links, deliverTable.Vc l
  /-- Redistribution at an edge router of its connected route for its subnet. -/
  orig : ∀ i, i < 500 → ∀ p x U, sLabel i = (0, p, x, U) → ∀ bp, network.routers[i]!.bgp = some bp →
    ∀ name mech, (name, mech) ∈ bgpOrigination (routerConfig i) bp →
    ∀ pol, name.bind (routerConfig i).routingPolicies.find? = some pol →
    ∀ y, NonBgpE p x U y →
      Triple (Bgp.redistribute (routerConfig i) bp pol mech y) True
        (fun o => ∃ z, o = some z ∧ BgpP (AE p x U) z ∧ z.network = y.network ∧
          z.communities.contains cDown = false ∧ (z.bgp.map (·.receivedFrom)) = some .self)
        (fun _ => False)

theorem networkB_eq : networkB = true := by native_decide

theorem size_eq : network.size = 500 := by
  have h := networkB_eq
  simp only [networkB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem stepCheck_eq : network.stepCheck = true := by
  have h := networkB_eq
  simp only [networkB, Bool.and_eq_true] at h
  exact h.1.2

theorem router_checks (i : Nat) (hi : i < 500) :
    routerShapeB i network.routers[i]! = true ∧ baseB i network.routers[i]! = true := by
  have h := networkB_eq
  simp only [networkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 i hi


end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-! ## Facts on prefixes -/

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

theorem subnet_idx {p x : Nat} (hx : x < 10) :
    serverSubnet ((10 * p + x) / 10) ((10 * p + x) % 10) = serverSubnet p x := by
  rw [show (10 * p + x) / 10 = p by omega, show (10 * p + x) % 10 = x by omega]

theorem ownE_of {n : Prefix} : ∀ {U : List Nat}, (∀ t ∈ U, Allowed t n) → OwnE U n
  | [], _ => trivial
  | t :: U, h => ⟨h t (by simp), ownE_of fun t' ht' => h t' (by simp [ht'])⟩

theorem nonBgpE_of {p x : Nat} (hp : p < 20) (hx : x < 10) {y : Route} (hb : y.bgp = none)
    (hg : y.generated = false) (hc : y.protocol = .connected) (hn : y.network = serverSubnet p x) :
    NonBgpE p x edgeTenantsTable[10 * p + x]! y := by
  refine ⟨hb, hg, hc, hn, ?_, ?_, ?_, ?_⟩ <;> rw [hn]
  · exact ownE_of fun t ht => ⟨10 * p + x, by omega, ht, (subnet_idx hx).symm⟩
  · rfl
  · exact ⟨p, x, hp, hx, rfl, rfl⟩
  · have h : ∀ i, i < 10 → AggrOK (aggrAS p i) (serverSubnet p x) :=
      fun i hi => ⟨p, i, hp, hi, rfl, x, hx, rfl⟩
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega)⟩

/-! ## Routers -/

theorem routers_get (i : Fin network.size) : network.routers[i.val]! = network.routers[i] :=
  getElem!_pos network.routers i.val i.isLt

theorem lt500 (i : Fin network.size) : i.val < 500 := size_eq ▸ i.isLt

theorem shape (i : Fin network.size) : routerShapeB i network.routers[i] = true := by
  rw [← routers_get]; exact (router_checks i (lt500 i)).1

theorem base_ok (i : Fin network.size) : baseB i network.routers[i] = true := by
  rw [← routers_get]; exact (router_checks i (lt500 i)).2

theorem routerConfig_eq (i : Fin network.size) : routerConfig i = network.routers[i].config := by
  simp only [routerConfig, routers_get]

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

/-! ## Labels and interfaces -/

/-- What a receiver gets is in its interface. -/
theorem rattr_pv (u v : Nat) (z : Route) (h : BgpP (RAttrK (kLabel u v)) z) : Pv v z := by
  obtain ⟨a, ha, hg, hA⟩ := h
  unfold Pv
  unfold kLabel at hA
  unfold sLabel rLabelK at *
  generalize parseHost (hostAt u) = su at hA
  generalize parseHost (hostAt v) = sv at hA ⊢
  obtain ⟨tu, pu, xu⟩ := su
  obtain ⟨tv, pv, xv⟩ := sv
  have hdown : ∀ (U : List Nat) (p x : Nat), AEdown z.network a → AE p x U z.network a := by
    intro U p x ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun _ => ⟨h3, h4⟩, fun h => (by rw [h2] at h; cases h)⟩
  have haa : ∀ q, AAdown z.network a → AA q z.network a := by
    intro q ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, fun _ => h5, fun h => (by rw [h4] at h; cases h), h6⟩
  rcases tu with _ | _ | _ | tu <;> rcases tv with _ | _ | _ | tv <;>
    simp only [RAttrK, RAttr, SAttr, ite_true, ite_false, reduceCtorEq] at hA ⊢ <;>
    first
      | exact Or.inl ⟨a, ha, hg, hdown _ _ _ hA⟩
      | exact ⟨a, ha, hg, hA⟩
      | exact ⟨a, ha, hg, haa _ hA⟩
      | skip

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

theorem shape_parts (i : Fin network.size) :
    network.routers[i].index = i ∧ network.routers[i].conditionalStatics.isEmpty = true ∧
    network.routers[i].vrf.generatedRoutes.isEmpty = true ∧
    network.routers[i].ospfLocal.isEmpty = true ∧ network.routers[i].isisLocal1.isEmpty = true ∧
    network.routers[i].isisLocal2.isEmpty = true ∧ network.routers[i].ospf.isNone = true ∧
    network.routers[i].isis.isNone = true ∧ network.routers[i].announcements.isEmpty = true ∧
    network.routers[i].externalPeers.isEmpty = true ∧ fwdRouterB network.routers[i] = true ∧
    network.routers[i].ospfLinks.isEmpty = true ∧ network.routers[i].isisLinks.isEmpty = true ∧
    (match network.routers[i].bgp with
      | some p => p.aggregates.isEmpty
      | none => false) = true ∧
    ∀ l ∈ network.routers[i].bgpLinks, l.sender < 500 ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true ∧
      l.session.reverse.advertiseInactive = true := by
  have h := shape i
  simp only [routerShapeB, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true',
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun l hl => by
    have := h15 l hl
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩⟩

theorem mem_allLinks (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ((v : Nat), l) ∈ allLinks := by
  unfold allLinks
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
  rw [(shape_parts v).1]
  exact List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

theorem all_empty {α : Type} {xs : Array α} {f : α → Bool} (h : xs.isEmpty = true) :
    xs.all f = true := by
  rw [Array.isEmpty_iff] at h; subst h; simp

/-- A BGP route in an interface is a BGP route. -/
theorem bgpP_isBgp {A : Prefix → BgpAttrs → Prop} {r : Route} (h : BgpP A r) :
    r.isBgpRoute = true := by
  obtain ⟨a, ha, hg, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

/-- The base routes fit. -/
theorem base_fits {p x : Nat} (hp : p < 20) (hx : x < 10) (v : Fin network.size) :
    ∀ y ∈ network.routers[v].base, FitsP (blk (serverSubnet p x)) (Pv network.routers[v].index) y := by
  intro y hy hin
  have hb := base_ok v
  simp only [baseB, Array.all_eq_true', List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at hb
  have hn : y.network = serverSubnet p x := by simpa [InBlock, blk] using hin
  rcases hb y hy (10 * p + x) (by omega) with h | ⟨⟨⟨hl, hbg⟩, hg⟩, hc⟩
  · exact absurd (hn.trans (subnet_idx hx).symm) h
  · rw [(shape_parts v).1]
    unfold Pv
    rw [show (10 * p + x) / 10 = p by omega, show (10 * p + x) % 10 = x by omega] at hl
    rw [hl]
    exact Or.inr (nonBgpE_of hp hx hbg hg hc hn)

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

theorem kLabel_fst (u v : Nat) : (kLabel u v).1 = sLabel u := by
  unfold kLabel; dsimp only; split <;> rfl

theorem pv_cases {u : Nat} {r : Route} (h : Pv u r) :
    BgpP (SAttr (sLabel u)) r ∨ ∃ p x U, sLabel u = (0, p, x, U) ∧ NonBgpE p x U r := by
  unfold Pv at h
  split at h
  · rename_i p x U heq
    rcases h with h | h
    · left; rw [heq]; exact h
    · right; exact ⟨p, x, U, heq, h⟩
  · left; exact h

theorem mem_keep (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v, session := l.session, label := kLabel l.sender v } :
      LinkSpec KLabel) ∈ keepTable.links :=
  List.mem_map.mpr ⟨_, mem_allLinks v hl, rfl⟩

theorem mem_keepMain (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h0 : (sLabel l.sender).1 = 0) :
    ({ sender := l.sender, receiver := v, session := l.session, main := true,
       label := kLabel l.sender v } : LinkSpec KLabel) ∈ keepMainTable.links :=
  List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_allLinks v hl, by simp [h0]⟩, rfl⟩

theorem send_fits (V : VCs) (d : Prefix) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {k : Router} (hk : network.routers[l.sender]? = some k)
    {x : Route} (hx : Pv l.sender x) :
    SendFitsP (blk d) (Pv network.routers[v].index) k l.session.reverse network.routers[v].config
      l.session x := by
  have hcu : k.config = routerConfig l.sender := by
    unfold routerConfig
    rw [getElem!_def, hk]
  have hcv : network.routers[v].config = routerConfig v := (routerConfig_eq v).symm
  rw [hcv, (shape_parts v).1]
  refine sendFitsP_of_main hcu ?_ ?_
  · rcases pv_cases hx with hb | ⟨p, y, U, _, hn⟩
    · have ht := V.keep _ (mem_keep v hl) x (by intro _ h; cases h)
        (show BgpP (SAttr (kLabel l.sender v).1) x by rw [kLabel_fst]; exact hb)
      exact triple_mono ht fun o ho z hz => rattr_pv l.sender v z (ho z hz).1
    · exact triple_bgp_none hn.1
  · intro hnb
    rcases pv_cases hx with hb | ⟨p, y, U, hlab, hn⟩
    · rw [bgpP_isBgp hb] at hnb; cases hnb
    · refine ⟨hn.2.1, ?_⟩
      have ht := V.keepMain _ (mem_keepMain v hl (by rw [hlab])) x (by intro _ h; cases h)
        (show KPreMain (kLabel l.sender v) x by unfold KPreMain; rw [kLabel_fst, hlab]; exact hn)
      exact triple_mono ht fun o ho z hz => rattr_pv l.sender v z (ho z hz).1

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

theorem origination_fits (V : VCs) (d : Prefix) (v : Fin network.size) :
    ∀ bp, network.routers[v].bgp = some bp → ∀ name mech,
      (name, mech) ∈ bgpOrigination network.routers[v].config bp →
      ∀ pol, name.bind network.routers[v].config.routingPolicies.find? = some pol →
      ∀ y, Pv network.routers[v].index y → InBlock (blk d) y →
      FitsOptP (blk d) (Pv network.routers[v].index)
        (Bgp.redistribute network.routers[v].config bp pol mech y) := by
  intro bp hbp name mech hm pol hpol y hy _
  rw [(shape_parts v).1] at hy ⊢
  rcases pv_cases hy with hb | ⟨p, x, U, hlab, hn⟩
  · rw [redistribute_bgpRoute (bgpP_isBgp hb)]
    intro z hz; cases hz
  · rw [← routerConfig_eq] at hm hpol ⊢
    have ht := V.orig v (lt500 v) p x U hlab bp (by rw [routers_get]; exact hbp) name mech hm pol
      hpol y hn
    intro z hz _
    obtain ⟨o, ho, z', rfl, hz', -⟩ := of_triple_ok ht
    rw [hz] at ho
    cases ho
    unfold Pv; rw [hlab]; exact Or.inl hz'

theorem blockRouter (V : VCs) {p x : Nat} (hp : p < 20) (hx : x < 10) (v : Fin network.size) :
    BlockRouterP network (blk (serverSubnet p x)) Pv NoMenu network.routers[v] := by
  obtain ⟨_, hst, hgen, hol, hil1, hil2, hospf, hisis, hann, hext, _, _, _, hagg, hlinks⟩ :=
    shape_parts v
  refine ⟨base_fits hp hx v, all_empty hst, all_empty hgen, all_empty hol, all_empty hil1,
    all_empty hil2, ?_, ?_, ?_⟩
  · simp only [Option.isNone_iff_eq_none] at hospf
    have h : network.routers[(v : Nat)].ospf = none := hospf
    simp [OspfOwnP, h]
  · simp only [Option.isNone_iff_eq_none] at hisis
    have h : network.routers[(v : Nat)].isis = none := hisis
    simp [IsisOwnP, h]
  · refine ⟨all_empty hann, ?_, origination_fits V _ v, ?_, ?_, ?_, ?_⟩
    · intro bp hbp
      rw [hbp] at hagg
      exact all_empty hagg
    · intro ip s hm
      rw [Array.isEmpty_iff] at hext
      rw [hext] at hm; simp at hm
    · intro l hl _ _
      exact (hlinks l hl).2.1
    · intro l hl _ _
      exact all_empty (hlinks l hl).2.2.1
    · intro l hl k hk y hy _
      exact send_fits V _ v hl hk hy

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Tenants.K20.network FatTree.Tenants.K20.snapshot

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem states_inv {d : Prefix} {Y : network.system.States} (hY : ∀ w, Inv d w (Y w)) (k : Nat) :
    KeepsBlockP (blk d) (Pv k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · simp only [h, ↓reduceDIte]; exact hY ⟨k, h⟩
  · simp only [h, ↓reduceDIte]; exact ⟨keepsBlockP_empty, allFwd_empty⟩

theorem states_self (Y : network.system.States) (v : Fin network.size) :
    network.states Y v = Y v := by
  unfold Network.states
  simp only [v.isLt, ↓reduceDIte]
  rfl

/-- **Updates keep the invariant.** -/
theorem inv_update (V : VCs) {p x : Nat} (hp : p < 20) (hx : x < 10) (v : Fin network.size)
    (Y : network.system.States) (inp : network.system.Input) (hq : Quiet network v inp)
    (hY : ∀ w, Inv (serverSubnet p x) w (Y w)) :
    Inv (serverSubnet p x) v (network.system.update v Y inp) := by
  have hq' : inp = #[] := hq
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_eq v Y inp (by simp [hq'])
  rw [heq]
  have hidx := (shape_parts v).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfwd, hol, hil, -, -⟩ := shape_parts v
  refine ⟨?_, ?_⟩
  · have := step_blockP (M := NoMenu) hst (blockRouter V hp hx v)
      (by rw [hidx]; exact (states_inv hY v).1)
      (by intro a ha; rw [hq'] at ha; simp at ha)
      (by intro l hl; rw [Array.isEmpty_iff] at hol; rw [hol] at hl; simp at hl)
      (by intro l hl; rw [Array.isEmpty_iff] at hil; rw [hil] at hl; simp at hl)
      (fun l _ => (states_inv hY l.sender).1)
    rw [hidx] at this
    exact this
  · exact step_fwd hst hfwd (fun k => (states_inv hY k).2)
      (by intro a ha; rw [hq'] at ha; simp at ha)

theorem inv_empty (d : Prefix) (v : Fin network.size) : Inv d v {} :=
  ⟨keepsBlockP_empty, allFwd_empty⟩

end FatTree.Tenants.K20.Sol
