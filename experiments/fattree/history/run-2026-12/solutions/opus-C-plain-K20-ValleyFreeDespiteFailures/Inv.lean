import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Orig
import experiments.fattree.runs.trial.LinksKeep
import experiments.fattree.runs.trial.LinksShort
import experiments.fattree.runs.trial.LinksMain

/-!
# The invariant: every router keeps the destination within its interface

`Inv v X`: the routes for the destination in the main and BGP RIBs of router `v` satisfy its
interface (`KeepsBlockP` with the symbolic predicates `Iface`), and every route is usable for
forwarding. An update keeps it (`step_blockP`), from the solver-proved link conditions
(`keep_vc`, `main_vc`), `edge0_0`'s origination (`orig_e00`) and the structural checks.

Everything is stated for a network `N` equal to `network` (`hN`), so that indexing its routers
never asks Lean to compute `network`.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory

/-- The interfaces, by router index. -/
def P (i : Nat) : Route → Prop := Iface (roleOf i)

/-- **The invariant.** -/
def Inv (v : Nat) (X : RouterState) : Prop := KeepsBlockP block (P v) X ∧ AllFwd X

/-- The facts `routerCheck` gives about a router. -/
structure RC (r : Router) (i : Nat) : Prop where
  index : r.index = i
  cfgIdx : i < snapshot.configs.size
  host : r.config.hostname = (snapshot.configs[i]!).hostname
  uniq : uniqueHost snapshot (snapshot.configs[i]!).hostname = true
  base : ∀ y ∈ r.base, block y.network = true →
    roleOf i = .e00 ∧ y.bgp = none ∧ y.protocol = .connected ∧ y.generated = false
  statics : r.conditionalStatics.all (outsideB block ·.network) = true
  gens : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  isis1 : r.isisLocal1.all (outsideB block ·.network) = true
  isis2 : r.isisLocal2.all (outsideB block ·.network) = true
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  ann : r.announcements.all (outsideB block ·.network) = true
  ext : r.externalPeers = #[]
  exportRib : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  fwd : fwdRouterB r = true
  links : ∀ l ∈ r.bgpLinks, l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    (∃ y ∈ r.base, y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
      y.nonRouting = false) ∧
    ∀ l' ∈ r.bgpLinks, l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender

theorem RC.of_check {r : Router} {i : Nat} (h : routerCheck r i = true) : RC r i := by
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hidx, hci, hhost, huniq, hbase, hst, hgen, hol, hi1, hi2, hospf, hisis, hol', hil', hann,
    hext, hexp, hbgp, hfwd, hlinks⟩ := h
  refine ⟨hidx, hci, hhost, huniq, ?_, hst, hgen, hol, hi1, hi2, ?_, ?_, ?_, ?_, hann, ?_, hexp, ?_,
    hfwd, ?_⟩
  · intro y hy hb
    have := Array.all_eq_true'.mp hbase y hy
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · simpa using hospf
  · simpa using hisis
  · simpa using hol'
  · simpa using hil'
  · simpa using hext
  · revert hbgp
    cases r.bgp with
    | none => simp
    | some p => intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨p, rfl, h⟩
  · intro l hl
    have := Array.all_eq_true'.mp hlinks l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.any_eq_true',
      beq_iff_eq, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨y, hy, hy1, hy2⟩⟩, h5⟩ := this
    refine ⟨h1, h2, Array.all_eq_true'.mpr h3, ⟨y, hy, hy1, hy2⟩, fun l' hl' he => ?_⟩
    rcases h5 l' hl' with h | h
    · exact absurd he h
    · exact h

/-! ## Facts about the interfaces -/

theorem ifaceB_iface {ρ : Role} {r : Route} (h : IfaceB ρ r) : Iface ρ r := by
  cases ρ <;> first | exact Or.inr h | exact h

theorem ifaceFrom_iface {ρ : Role} {ip : Ip} {z : Route} (h : IfaceFrom ρ ip z) : Iface ρ z := by
  cases ρ
  · exact h.elim
  all_goals obtain ⟨a, ha, -, hl⟩ := h; exact ⟨a, ha, hl⟩

theorem ifaceB_bgp {ρ : Role} {r : Route} (h : IfaceB ρ r) : r.isBgpRoute = true := by
  cases ρ
  · obtain ⟨a, ha, hg, -⟩ := h; simp [Route.isBgpRoute, ha, hg]
  all_goals obtain ⟨a, ha, hl⟩ := h; simp [Route.isBgpRoute, ha, hl.2.1]

/-- The interface of a router other than `edge0_0` has only BGP routes. -/
theorem iface_ne {ρ : Role} (hρ : ρ ≠ .e00) {r : Route} (h : Iface ρ r) : IfaceB ρ r := by
  cases ρ
  · exact absurd rfl hρ
  all_goals exact h

theorem inBlock_dst {r : Route} (h : InBlock block r) : r.network = FatTree.dst := by
  simpa [InBlock, block] using h

/-! ## The network's routers -/

section
variable (N : Network) (hN : N = network)
include hN

theorem rc (i : Fin N.size) : RC N.routers[i] i := RC.of_check (routerCheck_of N hN i)

theorem size_eq' : N.size = network.size := by rw [hN]

theorem config_eq (i : Fin N.size) : N.routers[i].config = configAt snapshot i := by
  have hrc := rc N hN i
  have hmem : N.routers[i].config ∈ snapshot.configs := by
    have key : ∀ M : Network, M = Network.ofSnapshot snapshot →
        ∀ j : Fin M.size, M.routers[j].config ∈ snapshot.configs := by
      intro M hM; rw [hM]; exact fun j => config_mem_of_ofSnapshot snapshot j
    exact key N hN i
  have hci := hrc.cfgIdx
  have hhost := hrc.host
  have huniq := hrc.uniq
  rw [getElem!_pos snapshot.configs i.val hci] at hhost huniq
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hci]
  exact config_eq_of_hostname snapshot hmem hci huniq hhost

theorem sender_lt {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    l.sender < N.size := by
  rw [size_eq' N hN]; exact ((rc N hN v).links l hl).1

theorem states_eq (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem sender_router {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) : k = N.routers[(⟨l.sender, sender_lt N hN hl⟩ : Fin N.size)] := by
  rw [Array.getElem?_eq_getElem (sender_lt N hN hl)] at hk
  exact (Option.some.inj hk).symm

theorem mem_allLinks (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v, session := l.session,
       label := ⟨roleOf l.sender, roleOf v⟩ } : LinkSpec Label) ∈ allLinks := by
  rw [show N.routers[v] = N.routers[v.val]! from (getElem!_pos N.routers v.val v.isLt).symm] at hl
  have hv := v.isLt
  generalize v.val = j at hl hv ⊢
  rw [hN] at hl hv
  unfold allLinks
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hv, List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩

/-- What a router sends of a route of its interface, imported, satisfies the receiver's
interface: the solver's `keep_vc` and `main_vc`. -/
theorem send_fits (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hb : InBlock block x) :
    SendFitsP block (IfaceFrom (roleOf v) l.session.remoteIp) k l.session.reverse
      N.routers[v].config l.session x := by
  have hspec := mem_allLinks N hN v hl
  have hkc : k.config = configAt snapshot l.sender := by
    rw [sender_router N hN hl hk, config_eq N hN]
  rw [config_eq N hN v]
  have hnet : ∀ p, some FatTree.dst = some p → x.network = p := by
    intro p hp; cases hp; exact inBlock_dst hb
  by_cases hB : IfaceB (roleOf l.sender) x
  · have ht := keep_vc ⟨l.sender, v, l.session, false, ⟨roleOf l.sender, roleOf v⟩⟩
      (keepTable_links ▸ hspec) x hnet hB
    refine sendFitsP_of_main hkc ht ?_
    intro hnb; rw [ifaceB_bgp hB] at hnb; cases hnb
  · -- A route of `edge0_0` without BGP attributes: its connected route.
    have he : roleOf l.sender = .e00 := by
      by_cases hne : roleOf l.sender = .e00
      · exact hne
      · exact absurd (iface_ne hne hx) hB
    have hx' : Iface .e00 x := he ▸ hx
    rcases hx' with ⟨hbn, hcon, hgen⟩ | hB'
    · refine sendFitsP_of_main hkc (triple_bgp_none hbn) fun _ => ⟨hgen, ?_⟩
      have hspec' : ({ sender := l.sender, receiver := v, session := l.session, main := true, label := ⟨roleOf l.sender, roleOf v⟩ } : LinkSpec Label) ∈ mainTable.links := by
        rw [mainTable_links]
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hspec, by rw [he]; rfl⟩, rfl⟩
      exact triple_mono (main_vc ⟨l.sender, v, l.session, true, ⟨roleOf l.sender, roleOf v⟩⟩ hspec' x hnet ⟨hbn, hcon, hgen⟩) fun o h z hz => (h z hz).1
    · exact absurd (he ▸ hB') hB

end

theorem fitsOptP_mono {Q R : Route → Prop} {e : EvalM (Option Route)} (h : FitsOptP block Q e)
    (hQR : ∀ z, Q z → R z) : FitsOptP block R e :=
  fun y hy hb => hQR y (h y hy hb)

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

section
variable (N : Network) (hN : N = network)
include hN

/-- What a router originates for the destination: nothing, except `edge0_0`'s own route. -/
theorem origination (v : Fin N.size) : ∀ p, N.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination N.routers[v].config p →
    ∀ pol, name.bind N.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, P v x → InBlock block x →
    FitsOptP block (IfaceB (roleOf v)) (Bgp.redistribute N.routers[v].config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hb
  by_cases hB : x.isBgpRoute = true
  · intro y hy; rw [redistribute_bgpRoute hB] at hy; cases hy
  have he : roleOf v = .e00 := by
    by_cases hne : roleOf v = .e00
    · exact hne
    · exact absurd (ifaceB_bgp (iface_ne hne hx)) hB
  have hv : v.val = 300 := (role_e00 N hN v).mp he
  have hx' : Iface .e00 x := he ▸ hx
  rcases hx' with ⟨hbn, hcon, hgen⟩ | hB'
  · obtain ⟨hid, hadm, hred, hind⟩ := e00_bgp N hN v hv p hp
    have hcfg := config_eq N hN v
    rw [hv] at hcfg
    have hexp := (rc N hN v).exportRib
    rw [hcfg] at hnm hpol hexp ⊢
    rw [he]
    simp only [bgpOrigination, hexp, if_true, hred, hind, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fitsOptP_of_triple (orig_e00 p hid hadm pol (by simpa [polNameE00] using hpol) x hbn
        (inBlock_dst hb))
    · simp at hpol
  · exact absurd (ifaceB_bgp hB') hB

theorem blockRouterP (v : Fin N.size) :
    BlockRouterP N block P (fun _ _ _ => False) N.routers[v] := by
  have hrc := rc N hN v
  have hidx := hrc.index
  refine { base := ?_, statics := hrc.statics, generated := hrc.gens, ospfLocal := hrc.ospfLocal,
           isisLocal1 := hrc.isis1, isisLocal2 := hrc.isis2, ospfOwn := ?_, isisOwn := ?_,
           bgp := ?_ }
  · intro y hy hb
    rw [hidx]
    obtain ⟨he, hbn, hcon, hgen⟩ := hrc.base y hy hb
    show Iface (roleOf v) y
    rw [he]
    exact Or.inl ⟨hbn, hcon, hgen⟩
  · unfold OspfOwnP; rw [hrc.ospf]; trivial
  · unfold IsisOwnP; rw [hrc.isis]; trivial
  · refine { announcements := hrc.ann, aggregates := ?_, origination := ?_, external := ?_,
             addPaths := ?_, generated := ?_, send := ?_ }
    · intro p hp
      obtain ⟨p', hp', hagg, -⟩ := hrc.bgp
      rw [hp] at hp'; cases hp'; exact hagg
    · intro p hp name mech hnm pol hpol x hx hb
      rw [hidx] at hx ⊢
      exact fitsOptP_mono (origination N hN v p hp name mech hnm pol hpol x hx hb)
        fun z hz => ifaceB_iface hz
    · intro ip s hs; rw [hrc.ext] at hs; simp at hs
    · intro l hl _ _; exact (hrc.links l hl).2.1
    · intro l hl _ _; exact (hrc.links l hl).2.2.1
    · intro l hl k hk x hx hb
      rw [hidx]
      exact (send_fits N hN v hl hk hx hb).mono fun z hz => ifaceFrom_iface hz

theorem inv_states (Y : Fin N.size → RouterState) (hY : ∀ w : Fin N.size, Inv w (Y w)) (k : Nat) :
    Inv k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlockP_empty, allFwd_empty⟩

/-- **An update keeps the invariant.** -/
theorem inv_step (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin N.size, Inv w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) : Inv v st := by
  have hrc := rc N hN v
  have hS := inv_states N hN Y hY
  refine ⟨?_, ?_⟩
  · have := step_blockP (M := fun _ _ _ => False) hst (blockRouterP N hN v) (hS _).1
      (by intro a ha; rw [hx] at ha; simp at ha)
      (by intro l hl; rw [hrc.ospfLinks] at hl; simp at hl)
      (by intro l hl; rw [hrc.isisLinks] at hl; simp at hl) (fun l _ => (hS _).1)
    rwa [hrc.index] at this
  · exact step_fwd hst hrc.fwd (fun k => (hS k).2) (by intro a ha; rw [hx] at ha; simp at ha)

theorem step_check' : N.stepCheck = true := by rw [hN]; exact step_check

theorem update_eq (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[]) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N (step_check' N hN) v Y x (by intro a ha; rw [hx] at ha; simp at ha)

theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin N.size, Inv w (Y w)) : Inv v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq N hN v Y x hx
  rw [heq]
  exact inv_step N hN v Y x hx hY hst

end

end FatTree.Plain.K20.Sol
