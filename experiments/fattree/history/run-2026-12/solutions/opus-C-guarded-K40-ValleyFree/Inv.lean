import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Redist

/-!
# The invariant

Every router keeps the destination block within its interface (`KeepsBlockP`, by
`step_blockP`), and every route it holds is usable for forwarding (`AllFwd`). The conditions
on the BGP links are the table's (`tableOk`), proved by the solver.
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

/-- The interface of router `u`. -/
def P (u : Nat) : Route → Prop := Iface (roleAt u)

/-- No peer outside the network. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x ∧ AllFwd x

theorem inv_empty (v : Fin network.size) : Inv v {} :=
  ⟨keepsBlockP_empty, by intro y hy; simp [RouterState.routes] at hy⟩

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlockP_empty, by intro y hy; simp [RouterState.routes] at hy⟩

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem recv_iface {r : Role} {z : Route} (h : Recv r z) : Iface r z := by
  cases r <;> simp only [Recv, Iface] at h ⊢ <;> first | exact h | exact ⟨h.1, Or.inr h.2⟩

theorem postOf_all {lab : Label} {ip : Ip} {o : Option Route} (h : PostOf lab ip o) :
    ∀ z, o = some z → Recv lab.2.1 z := by
  unfold PostOf at h
  split at h
  · obtain ⟨z, rfl, -, -, hz⟩ := h
    intro z' hz'; cases hz'; exact hz
  · exact h

theorem isBgp_of_iface {r : Role} {x : Route} (hr : r ≠ .e00) (h : Iface r x) :
    x.isBgpRoute = true := by
  cases r <;> simp only [Iface, IfR, IfRE] at h
  all_goals first
    | exact absurd rfl hr
    | exact h.elim
    | (obtain ⟨hg, -, a, ha, -⟩ := h; simp [Route.isBgpRoute, ha, hg])

theorem ifB_isBgp {x : Route} (hg : x.generated = false) (h : IfB x) : x.isBgpRoute = true := by
  obtain ⟨a, ha, -⟩ := h
  simp [Route.isBgpRoute, ha, hg]

/-- The links of router `v` are in the table. -/
theorem spec_mem (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (m : Bool) (hm : m = false ∨ roleAt l.sender = .e00) :
    spec l.sender v.val l.session m ∈ table.links := by
  show _ ∈ mkLinks
  unfold mkLinks
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
  unfold linksOf
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [index_eq v]
  rcases hm with rfl | he
  · exact List.mem_cons_self
  · cases m
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      simp [he]

theorem tableVc (s : LinkSpec Label) (hs : s ∈ table.links) (x : Route)
    (hx : x.network = FatTree.dst) (hpre : PreOf s.label x) :
    Triple (xfer s.main (table.cfg s.sender) (table.cfg s.receiver) s.session x) True
      (PostOf s.label s.session.remoteIp) (ErrOf s.label) :=
  tableOk s hs x (fun p hp => by cases hp; exact hx) hpre

theorem spec_label (s r : Nat) (ses : Bgp.Session) (m : Bool) :
    (spec s r ses m).label = (roleAt s, roleAt r, m) := rfl
theorem spec_main (s r : Nat) (ses : Bgp.Session) (m : Bool) : (spec s r ses m).main = m := rfl
theorem spec_sender (s r : Nat) (ses : Bgp.Session) (m : Bool) : (spec s r ses m).sender = s := rfl
theorem spec_receiver (s r : Nat) (ses : Bgp.Session) (m : Bool) :
    (spec s r ses m).receiver = r := rfl
theorem spec_session (s r : Nat) (ses : Bgp.Session) (m : Bool) :
    (spec s r ses m).session = ses := rfl

/-- The verification condition of a link of router `v`, on its routers' configurations. -/
theorem table_cfg : table.cfg = fun u => (network.routers[u]!).config := by
  unfold table; rfl

theorem cfg_sender {l : BgpLink} {k : Router} (hk : network.routers[l.sender]? = some k) :
    table.cfg l.sender = k.config := by
  have hk' : (network.routers[l.sender]!) = k := by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
    exact getElem!_pos network.routers l.sender hlt
  simp only [table_cfg]; rw [hk']

theorem cfg_recv (v : Fin network.size) : table.cfg v.val = network.routers[v].config := by
  simp only [table_cfg]; rw [getElem!_pos network.routers v.val v.isLt, Fin.getElem_fin]

theorem link_vc (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (m : Bool)
    (hm : m = false ∨ roleAt l.sender = .e00) (x : Route) (hx : x.network = FatTree.dst)
    (hpre : PreOf (roleAt l.sender, roleAt v.val, m) x) :
    Triple (xfer m k.config network.routers[v].config l.session x) True
      (PostOf (roleAt l.sender, roleAt v.val, m) l.session.remoteIp)
      (ErrOf (roleAt l.sender, roleAt v.val, m)) := by
  have h2 := tableVc (spec l.sender v.val l.session m) (spec_mem v hl m hm) x hx
    (by rw [spec_label]; exact hpre)
  rw [spec_label, spec_main, spec_sender, spec_receiver, spec_session, cfg_sender hk,
    cfg_recv v] at h2
  exact h2

theorem blk_dst {x : Route} (h : InBlock blk x) : x.network = FatTree.dst := by
  simpa [InBlock, blk] using h

/-- The conditions on the BGP links of router `v`. -/
theorem send_recv (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks, ∀ k,
    network.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock blk x →
    SendFitsP blk (Recv (roleAt v.val)) k l.session.reverse network.routers[v].config
      l.session x := by
  intro l hl k hk x hx hin

  have hnet := blk_dst hin
  have hmain : x.isBgpRoute = false → x.generated = false ∧
      Triple (transferMain k.config network.routers[v].config l.session x) True
        (fun o => ∀ z, o = some z → Recv (roleAt v.val) z) (fun _ => True) := by
    intro hb
    by_cases he : roleAt l.sender = .e00
    · have hx' : Iface .e00 x := by simpa [P, he] using hx
      obtain ⟨hg, (⟨hbn, -⟩ | hB)⟩ := hx'
      · refine ⟨hg, ?_⟩
        have ht := link_vc v hl hk true (Or.inr he) x hnet (by rw [he]; exact ⟨hg, hbn⟩)
        exact triple_weaken' ht (fun o ho z hz => postOf_all ho z hz)
          (fun _ _ => trivial)
      · rw [ifB_isBgp hg hB] at hb; cases hb
    · rw [isBgp_of_iface he hx] at hb; cases hb
  refine sendFitsP_of_main rfl ?_ hmain
  by_cases he : roleAt l.sender = .e00
  · have hx' : Iface .e00 x := by simpa [P, he] using hx
    obtain ⟨hg, (⟨hbn, -⟩ | hB)⟩ := hx'
    · exact triple_bgp_none hbn
    · have ht := link_vc v hl hk false (Or.inl rfl) x hnet (by rw [he]; exact ⟨hg, hB⟩)
      exact triple_weaken' ht (fun o ho z hz => postOf_all ho z hz)
        (fun _ _ => trivial)
  · have hpre : PreOf (roleAt l.sender, roleAt v.val, false) x := by
      have hx' : Iface (roleAt l.sender) x := hx
      revert hx'
      cases hr : roleAt l.sender with
      | e00 => exact absurd hr he
      | _ => exact id
    have ht := link_vc v hl hk false (Or.inl rfl) x hnet hpre
    exact triple_weaken' ht (fun o ho z hz => postOf_all ho z hz)
      (fun _ _ => trivial)

theorem send_ok (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks, ∀ k,
    network.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock blk x →
    SendFitsP blk (P network.routers[v].index) k l.session.reverse network.routers[v].config
      l.session x := by
  intro l hl k hk x hx hin
  rw [index_eq v]
  exact (send_recv v l hl k hk x hx hin).mono fun z hz => recv_iface hz

/-- The checks on router `v`, one by one. -/
theorem routerOk_parts (v : Fin network.size) :
    let r := network.routers[v]
    (r.base.all (fun y => !blk y.network ||
      (roleAt r.index == .e00 && !y.generated && y.bgp.isNone && y.protocol == .connected))) = true ∧
    (roleAt r.index != .e00 || r.base.any (fun y => y.network == FatTree.dst && !y.nonRouting)) = true ∧
    (roleAt r.index == .e00 || r.base.all (outsideB blk ·.network)) = true ∧
    r.conditionalStatics.all (outsideB blk ·.network) = true ∧
    r.vrf.generatedRoutes.all (outsideB blk ·.network) = true ∧
    r.ospfLocal.all (outsideB blk ·.network) = true ∧
    r.isisLocal1.all (outsideB blk ·.network) = true ∧
    r.isisLocal2.all (outsideB blk ·.network) = true ∧
    r.ospf.isNone = true ∧ r.isis.isNone = true ∧
    r.announcements.all (outsideB blk ·.network) = true ∧
    (match r.bgp with
      | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath &&
          (roleAt r.index != .e00 ||
            (p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone &&
             p.routerId == ⟨2886730148⟩))
      | none => false) = true ∧
    r.externalPeers.isEmpty = true ∧
    r.config.exportBgpFromBgpRib = true ∧
    (roleAt r.index != .other) = true ∧
    fwdRouterB r = true ∧
    r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != r.index &&
      !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
      r.base.any (fun c => !c.nonRouting && !c.nonForwarding &&
        c.network == Prefix.make l.session.remoteIp c.network.len)) = true := by
  have h := routerOk v
  rw [routerOkB.eq_1] at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- Router `v`'s BGP process. -/
theorem bgp_some (v : Fin network.size) : ∃ p, network.routers[v].bgp = some p ∧
    p.aggregates.all (outsideB blk ·.network) = true ∧ (Bgp.ribSettings p).multipath = false ∧
    (roleAt v.val = .e00 → p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none ∧ p.routerId = ⟨2886730148⟩) := by
  have h := (routerOk_parts v).2.2.2.2.2.2.2.2.2.2.2.1
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, Option.isNone_iff_eq_none] at h
    refine ⟨p, hp, h.1.1, h.1.2, fun he => ?_⟩
    rw [index_eq v] at h
    rcases h.2 with h' | h'
    · exact absurd he h'
    · exact ⟨h'.1.1, h'.1.2, h'.2⟩
  · cases h

theorem links_ok (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size ∧ l.sender ≠ v.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true ∧
    ∃ c ∈ network.routers[v].base, c.nonRouting = false ∧ c.nonForwarding = false ∧
      c.network = Prefix.make l.session.remoteIp c.network.len := by
  have h := (routerOk_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [Array.all_eq_true'] at h
  have h := h l hl
  rw [index_eq v] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.any_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c, hc, ⟨h5, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, c, hc, h5, h6, h7⟩

theorem e00_fin : 1200 < network.size := by rw [size_eq]; decide

theorem base_ok (v : Fin network.size) :
    ∀ y ∈ network.routers[v].base, FitsP blk (P network.routers[v].index) y := by
  have hbase := (routerOk_parts v).1
  rw [index_eq v] at hbase ⊢
  intro y hy hin
  rw [Array.all_eq_true'] at hbase
  have := hbase y hy
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at this
  rcases this with h | ⟨⟨⟨hr, hg⟩, hb⟩, hpr⟩
  · rw [InBlock] at hin; rw [hin] at h; cases h
  · show Iface (roleAt v.val) y
    rw [hr]
    exact ⟨by simpa using hg, Or.inl ⟨hb, hpr⟩⟩

theorem cfg_v1200 (v : Fin network.size) (hv : v.val = 1200) :
    network.routers[v].config = snapshot.configs[1200]! := by
  have : network.routers[v] = network.routers[1200]'e00_fin := by
    simp only [Fin.getElem_fin, hv]
  rw [this]; exact config_e00 e00_fin

theorem orig_e00 (v : Fin network.size) (he : roleAt v.val = .e00) (p : BgpProcess)
    (hp : network.routers[v].bgp = some p) (name : Option String) (mech : OriginMechanism)
    (hmem : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol) (x : Route)
    (hin : InBlock blk x) (hg : x.generated = false) (hbn : x.bgp = none)
    (hpr : x.protocol = .connected) :
    FitsOptP blk (Recv .e00) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  obtain ⟨p', hp', -, -, he00⟩ := bgp_some v
  rw [hp] at hp'; cases hp'
  obtain ⟨hrn, hin', hid⟩ := he00 he
  have hexp := (routerOk_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : v.val = 1200 := (role_e00 v.val v.isLt).mp he
  unfold bgpOrigination at hmem
  rw [hexp] at hmem
  simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hrn] at hpol
    rw [cfg_v1200 v hv] at hpol ⊢
    simp only [Option.bind_some] at hpol
    have hpol' : pol = (NameMap.find? snapshot.configs[1200]!.routingPolicies redistName).get! := by
      rw [hpol]; rfl
    subst hpol'
    have ht := redist_vc p hid x (blk_dst hin) hbn hg hpr
    exact fitsOptP_of_triple (triple_weaken' ht (fun o ho z hz => by
      obtain ⟨z', hz1, hz'⟩ := ho
      have : z' = z := by rw [hz1] at hz; exact Option.some.inj hz
      subst this
      exact hz') (fun _ h => h.elim))
  · rw [hin'] at hpol; cases hpol

theorem fitsOptP_mono {Q R : Route → Prop} {e : EvalM (Option Route)} (h : FitsOptP blk Q e)
    (hQR : ∀ z, Q z → R z) : FitsOptP blk R e :=
  fun y hy hin => hQR y (h y hy hin)

theorem orig_ok (v : Fin network.size) : ∀ p, network.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[v].config p →
    ∀ pol, name.bind network.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, P network.routers[v].index x → InBlock blk x →
    FitsOptP blk (P network.routers[v].index) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  intro p hp name mech hmem pol hpol x hx hin
  rw [index_eq v] at hx ⊢
  by_cases he : roleAt v.val = .e00
  · have hx' : Iface .e00 x := by simpa [P, he] using hx
    obtain ⟨hg, (⟨hbn, hpr⟩ | hB)⟩ := hx'
    · refine fitsOptP_mono (orig_e00 v he p hp name mech hmem pol hpol x hin hg hbn hpr) ?_
      intro z hz
      show Iface (roleAt v.val) z
      rw [he]; exact recv_iface hz
    · intro y hy _
      rw [redistribute_bgp (ifB_isBgp hg hB)] at hy; cases hy
  · intro y hy _
    rw [redistribute_bgp (isBgp_of_iface he hx)] at hy; cases hy

theorem ospfOwn_none {Q : Route → Prop} {r : Router} (h : r.ospf = none) : OspfOwnP blk Q r := by
  unfold OspfOwnP
  split
  · simp_all
  · trivial

theorem isisOwn_none {Q : Route → Prop} {r : Router} (h : r.isis = none) : IsisOwnP blk Q r := by
  unfold IsisOwnP
  split
  · simp_all
  · trivial

/-- The conditions of `step_blockP` on router `v`. -/
theorem blockRouterP (v : Fin network.size) : BlockRouterP network blk P M network.routers[v] := by
  have hc := routerOk_parts v
  obtain ⟨-, -, -, hstat, hgen, hol, hil1, hil2, hospf, hisis, hann, -, hext, -, -, -,
    -⟩ := hc
  obtain ⟨p, hp, hagg, -, -⟩ := bgp_some v
  refine ⟨base_ok v, hstat, hgen, hol, hil1, hil2, ?_, ?_, ?_⟩
  · exact ospfOwn_none (Option.isNone_iff_eq_none.mp hospf)
  · exact isisOwn_none (Option.isNone_iff_eq_none.mp hisis)
  · refine ⟨hann, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hagg, orig_ok v, ?_, ?_, ?_,
      send_ok v⟩
    · intro ip s hs
      rw [Array.isEmpty_iff] at hext
      rw [hext] at hs; simp at hs
    · intro l hl k _
      exact (links_ok v hl).2.2.1
    · intro l hl k _
      exact (links_ok v hl).2.2.2.1

/-- One update keeps the invariant. -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_ok network stepOk v Y #[] (by simp)
  rw [heq]
  have hfwd := (routerOk_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, step_fwd hst hfwd (fun k => (states_inv hY k).2) (by simp)⟩
  have h := step_blockP (M := M) hst (blockRouterP v)
    (by rw [index_eq v]; exact (states_inv hY _).1) (by simp)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [index_eq v] at h
  exact h

end FatTree.Guarded.K40.Sol
