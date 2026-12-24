import experiments.fattree.runs.trial.Defs
import experiments.fattree.spec.Properties.Reach

/-!
# The proof, generic in the snapshot

The invariant (`KeepsBlockP` with the interfaces of `Defs`, and every route usable for
forwarding), kept by every update; the conditions it needs on each router (`BlockRouterP`):
structural ones checked by computation (`structOk`), those about routes by the verification
conditions of the table of links (`table`), proved by the solver.
-/

namespace FatTree.PlainSol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The block: the destination. -/
def block : Prefix → Bool := (· == dst)

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = dst := by
  simp [InBlock, block]

section
variable (N : Network)

/-- The interface of router `i`. -/
def PI (i : Nat) : Route → Prop := P (role N i)

/-- The invariant of a router. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlockP block (PI N v) x ∧ AllFwd x

/-- Outside the block. -/
def outside (rs : Array Route) : Bool := rs.all (outsideB block ·.network)

/-- The structural facts about router `i`, by computation: no OSPF or IS-IS, nothing in the
block but its BGP routes (and, at `edge0_0`, its connected route), no add-path, no
multipath, no peer outside the network, links from routers of the network. -/
def routerStructOk (i : Nat) (r : Router) : Bool :=
  r.index == i && r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.isEmpty && r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)) &&
  r.base.all (fun y => outsideB block y.network ||
    (role N i == .e00 && y.bgp.isNone && !y.generated && y.metric == 0)) &&
  fwdRouterB r

def structOk : Bool :=
  N.stepCheck && (List.finRange N.size).all fun i => routerStructOk N i N.routers[i]

theorem routerStructOk_of (h : structOk N = true) (i : Fin N.size) :
    routerStructOk N i N.routers[i] = true := by
  simp only [structOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 i (List.mem_finRange i)

theorem stepCheck_of (h : structOk N = true) : N.stepCheck = true := by
  simp only [structOk, Bool.and_eq_true] at h
  exact h.1

/-- The facts `routerStructOk` gives. -/
structure RouterFacts (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  statics : r.conditionalStatics.all (outsideB block ·.network) = true
  generated : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : r.isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : r.isisLocal2.all (outsideB block ·.network) = true
  announcements : r.announcements.all (outsideB block ·.network) = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  external : r.externalPeers = #[]
  fromRib : r.config.exportBgpFromBgpRib = true
  links : ∀ l ∈ r.bgpLinks, l.sender < N.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true
  base : ∀ y ∈ r.base, outsideB block y.network = true ∨
    (role N i = .e00 ∧ y.bgp = none ∧ y.generated = false ∧ y.metric = 0)
  fwd : fwdRouterB r = true

theorem routerFacts_of {i : Nat} {r : Router} (h : routerStructOk N i r = true) :
    RouterFacts N i r := by
  simp only [routerStructOk, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, ho⟩, his⟩, hol⟩, hil⟩, hst⟩, hgen⟩, hloc⟩, hl1⟩, hl2⟩, hann⟩, hbgp⟩,
    hext⟩, hrib⟩, hlinks⟩, hbase⟩, hfwd⟩ := h
  refine ⟨hi, ho, his, hol, hil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hext, hrib, ?_, ?_, hfwd⟩
  · exact hst
  · exact hgen
  · exact hloc
  · exact hl1
  · exact hl2
  · exact hann
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbgp
      exact ⟨p, hp, hbgp.1, hbgp.2⟩
    · cases hbgp
  · intro l hl
    have := (Array.all_eq_true'.mp hlinks) l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro y hy
    have := (Array.all_eq_true'.mp hbase) y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3, h4⟩

theorem facts (h : structOk N = true) (i : Fin N.size) : RouterFacts N i N.routers[i] :=
  routerFacts_of N (routerStructOk_of N h i)

end

/-! ## The routes of the interfaces -/

theorem P_bgp {ρ : Role} (hρ : ρ ≠ .e00) {r : Route} (h : P ρ r) :
    ∃ a, r.bgp = some a ∧ Learned r a := by
  cases ρ with
  | e00 => exact absurd rfl hρ
  | _ => obtain ⟨a, ha, hl, _⟩ := h; exact ⟨a, ha, hl⟩

theorem P_isBgp {ρ : Role} (hρ : ρ ≠ .e00) {r : Route} (h : P ρ r) : r.isBgpRoute = true := by
  obtain ⟨a, ha, hl⟩ := P_bgp hρ h
  simp [Route.isBgpRoute, ha, hl.2.2.2.2.1]

theorem P_e00 {r : Route} (h : P .e00 r) : POrigin r := h

/-! ## The links' conditions -/

section
variable (N : Network) (s : Snapshot)

/-- The routers' configurations are the snapshot's, in order. -/
def ConfigsAt : Prop := ∀ i (h : i < N.size), N.routers[i].config = configAt s i

/-- The verification conditions of every link of the table. -/
def VCs : Prop := ∀ l ∈ (table N s).links, (table N s).Vc l

variable {N}

theorem getElem?_router {i : Nat} {k : Router} (hk : N.routers[i]? = some k) :
    ∃ h : i < N.size, N.routers[i] = k := by
  rcases Array.getElem?_eq_some_iff.mp hk with ⟨h, he⟩
  exact ⟨h, he⟩

theorem mem_linksOf {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    {sp : LinkSpec Lbl} (hs : sp ∈ specsOf N v l) : sp ∈ linksOf N := by
  unfold linksOf
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr v.isLt, ?_⟩
  have : N.routers[v.val]? = some N.routers[v] := Array.getElem?_eq_getElem v.isLt
  rw [this]
  exact List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, hs⟩

/-- The condition of a link with label `lb`, as a triple. -/
theorem vc_of {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hvc : VCs N s) {main : Bool} {lb : Lbl}
    (hs : ({ sender := l.sender, receiver := v, session := l.session, main, label := lb } :
      LinkSpec Lbl) ∈ specsOf N v l)
    {x : Route} (hx : x.network = dst) (hpre : Pre lb x) :
    Triple (xfer main (configAt s l.sender) (configAt s v) l.session x) True
      (Post lb l.session.remoteIp) (Err lb) :=
  hvc _ (mem_linksOf hl hs) x (fun p hp => by cases hp; exact hx) hpre

theorem keep_mem (v : Fin N.size) (l : BgpLink) :
    ({ sender := l.sender, receiver := v, session := l.session,
       label := ⟨role N v, role N l.sender, .keep, 0⟩ } : LinkSpec Lbl) ∈ specsOf N v l := by
  simp [specsOf]

theorem deliver_mem (v : Fin N.size) (l : BgpLink) (h : (role N l.sender).d + 1 = (role N v).d) :
    ({ sender := l.sender, receiver := v, session := l.session,
       label := ⟨role N v, role N l.sender, .deliver, asOf N v⟩ } : LinkSpec Lbl) ∈
      specsOf N v l := by
  simp [specsOf, h]

theorem keepMain_mem (v : Fin N.size) (l : BgpLink) (h : role N l.sender = .e00) :
    ({ sender := l.sender, receiver := v, session := l.session, main := true,
       label := ⟨role N v, role N l.sender, .keepMain, 0⟩ } : LinkSpec Lbl) ∈
      specsOf N v l := by
  simp [specsOf, h]

/-- What a neighbor sends of a route of its interface, imported, is in the receiver's
interface, and comes from the neighbor. -/
theorem send_keep (hcfg : ConfigsAt N s) (hvc : VCs N s) {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {x : Route} (hx : PI N l.sender x) (hin : InBlock block x) :
    SendFitsP block (fun z => PI N v z ∧ From l.session.remoteIp z) k l.session.reverse
      N.routers[v].config l.session x := by
  obtain ⟨hlt, rfl⟩ := getElem?_router hk
  have hnet : x.network = dst := inBlock_iff.mp hin
  rw [show N.routers[v].config = configAt s v from hcfg v v.isLt]
  refine sendFitsP_of_main (hcfg _ hlt) ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact vc_of s hl hvc (keep_mem v l) hnet ⟨hx, a, hb⟩
  · intro hnb
    by_cases he : role N l.sender = .e00
    · have hx' : POrigin x := by unfold PI at hx; rw [he] at hx; exact hx
      have hg : x.generated = false := hx'.1
      have hbn : x.bgp = none := by
        cases hb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hg] at hnb
      refine ⟨hg, ?_⟩
      have ht := vc_of s hl hvc (keepMain_mem v l he) hnet
        (show Pre ⟨role N v, role N l.sender, .keepMain, 0⟩ x from ⟨hx, hbn, hg⟩)
      exact triple_mono ht fun o h z hz => ⟨(h z hz).1, (h z hz).2.2⟩
    · rw [P_isBgp he hx] at hnb; cases hnb

theorem send_fits (hcfg : ConfigsAt N s) (hvc : VCs N s) {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {x : Route} (hx : PI N l.sender x) (hin : InBlock block x) :
    SendFitsP block (PI N v) k l.session.reverse N.routers[v].config l.session x :=
  (send_keep s hcfg hvc hl hk hx hin).mono fun _ h => h.1

end

/-! ## One update keeps the invariant -/

section
variable (N : Network) (s : Snapshot)

/-- What `edge0_0` redistributes of its non-BGP routes for the destination fits its interface. -/
def OrigOk : Prop :=
  ∀ v : Fin N.size, role N v = .e00 → ∀ p, N.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination (configAt s v) p →
    ∀ pol, name.bind (configAt s v).routingPolicies.find? = some pol →
    ∀ x : Route, x.network = dst → x.bgp = none → x.generated = false → x.metric = 0 →
    Triple (Bgp.redistribute (configAt s v) p pol mech x) True
      (fun o => ∀ z, o = some z → POrigin z ∧ ∃ a, z.bgp = some a) (fun _ => True)

variable {N}

theorem blockRouter (hst : structOk N = true) (hcfg : ConfigsAt N s) (hvc : VCs N s)
    (horig : OrigOk N s) (v : Fin N.size) :
    BlockRouterP N block (PI N) (fun _ _ _ => False) N.routers[v] := by
  have F := facts N hst v
  have hidx : N.routers[v].index = v := F.index
  obtain ⟨p, hp, hagg, _⟩ := F.bgp
  refine ⟨?_, F.statics, F.generated, F.ospfLocal, F.isisLocal1, F.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy hin
    rcases F.base y hy with h | ⟨he, hb, hg, hm⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [hidx]; unfold PI; rw [he]
      exact ⟨hg, hm, fun a ha => by rw [hb] at ha; cases ha⟩
  · unfold OspfOwnP; rw [F.ospf]; trivial
  · unfold IsisOwnP; rw [F.isis]; trivial
  · refine ⟨F.announcements, fun p' hp' => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp] at hp'; cases hp'; exact hagg
    · intro p' hp' name mech hmem pol hpol x hx hin
      rw [hidx] at hx ⊢
      by_cases hxb : x.isBgpRoute = true
      · intro y hy; rw [redistribute_bgpRoute hxb] at hy; cases hy
      · have he : role N v = .e00 := by
          by_cases hne : role N v = .e00
          · exact hne
          · exact absurd (P_isBgp hne hx) hxb
        have hx' : POrigin x := by unfold PI at hx; rw [he] at hx; exact hx
        have hbn : x.bgp = none := by
          cases hb : x.bgp with
          | none => rfl
          | some a => simp [Route.isBgpRoute, hb, hx'.1] at hxb
        have hc : N.routers[v].config = configAt s v := hcfg v v.isLt
        rw [hc] at hmem hpol ⊢
        have ht := horig v he p' hp' name mech hmem pol hpol x (inBlock_iff.mp hin) hbn hx'.1
          hx'.2.1
        intro y hy _
        unfold PI; rw [he]
        exact (of_triple ht hy y rfl).1
    · intro ip s' hmem; rw [F.external] at hmem; simp at hmem
    · intro l hl k _; exact (F.links l hl).2.1
    · intro l hl k _; exact (F.links l hl).2.2
    · intro l hl k hk x hx hin
      rw [hidx]
      exact send_fits s hcfg hvc hl hk hx hin

theorem states_inv {Y : N.system.States} {Q : Fin N.size → RouterState → Prop} (h : ∀ w, Q w (Y w))
    {k : Nat} (hk : k < N.size) : Q ⟨k, hk⟩ (N.states Y k) := by
  simp only [Network.states, hk, ↓reduceDIte]; exact h _

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy; simp [RouterState.routes] at hy

/-- **The invariant**: every update keeps it. -/
theorem inv_update (hst : structOk N = true) (hcfg : ConfigsAt N s) (hvc : VCs N s)
    (horig : OrigOk N s) (v : Fin N.size) (Y : N.system.States) (x : N.system.Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv N w (Y w)) : Inv N v (N.system.update v Y x) := by
  have F := facts N hst v
  obtain ⟨st, hstep, heq⟩ := update_ok N (stepCheck_of N hst) v Y x (by
    intro a ha; rw [show x = #[] from hx] at ha; simp at ha)
  rw [heq]
  have hidx : N.routers[v].index = v := F.index
  refine ⟨?_, ?_⟩
  · have := step_blockP (P := PI N) (M := fun _ _ _ => False) hstep
      (blockRouter s hst hcfg hvc horig v) ?_ ?_ ?_ ?_ ?_
    · rw [hidx] at this; exact this
    · rw [hidx]; exact states_inv (fun w => (hY w).1) v.isLt
    · intro a ha; rw [show x = #[] from hx] at ha; simp at ha
    · intro l hl; rw [F.ospfLinks] at hl; simp at hl
    · intro l hl; rw [F.isisLinks] at hl; simp at hl
    · intro l hl
      exact states_inv (Q := fun w y => KeepsBlockP block (PI N w) y) (fun w => (hY w).1)
        (F.links l hl).1
  · refine step_fwd hstep F.fwd (fun k => ?_) ?_
    · by_cases hk : k < N.size
      · exact states_inv (Q := fun _ y => AllFwd y) (fun w => (hY w).2) hk
      · simp only [Network.states, hk, ↓reduceDIte]; exact allFwd_empty
    · intro a ha; rw [show x = #[] from hx] at ha; simp at ha

end

end FatTree.PlainSol
