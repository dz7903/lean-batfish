import experiments.fattree.runs.trial.Facts
import LeanBatfishLib.Smt.Keeps
import LeanBatfishLib.Smt.Links

/-!
# The invariant: every router keeps the destination within its interface

`KeepsBlockP blk (Iface i)`: the routes of router `i`'s main and BGP RIBs for the destination
satisfy its interface. Every update keeps it (`inv_update`, by `step_blockP`): the conditions on
the BGP sessions come from `keepOk` (the solver), those on what `edge0_0` originates from
`redist_keeps` (the solver), and the others are facts of the configurations.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- What peers outside the network announce: nothing. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem link_facts {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) :
    l.sender < N.size ∧ l.session.reverse.additionalPaths = false ∧
      l.session.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true := by
  have h := Array.all_eq_true'.mp (f_links i) l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem sender_router {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) : k = N.routers[(⟨l.sender, (link_facts hl).1⟩ : Fin N.size)] := by
  rw [Array.getElem?_eq_getElem (link_facts hl).1] at hk
  exact (Option.some.inj hk).symm

/-- What a neighbor sends of a route of its interface, imported, is in the receiver's
interface: the solver's conditions of `keepTable`. -/
theorem send_fitsB (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) (x : Route) (hx : Iface l.sender x) (hin : InBlock blk x) :
    SendFitsP blk (IfaceB N.routers[i].index) k l.session.reverse N.routers[i].config l.session x := by
  have hkc : k.config = configAt FatTree.Irregular.K4.snapshot l.sender := by
    rw [sender_router hl hk]; exact cfg_eq _
  have hn : x.network = FatTree.dst := inBlock_iff.mp hin
  have hnet : ∀ p, keepTable.net = some p → x.network = p := by
    intro p hp; cases hp; exact hn
  rw [cfg_eq i]
  rw [← index_eq i]
  apply sendFitsP_of_main hkc
  · rcases hx with hxb | ⟨_, _, hbn⟩
    · exact keepOk _ (mem_keepLinks (Array.getElem_mem _) hl (m := false) (by simp)) x hnet hxb
    · exact triple_bgp_none hbn
  · intro hbg
    rcases hx with ⟨hg, -, a, ha, -⟩ | ⟨h12, hg, hbn⟩
    · exfalso; simp [Route.isBgpRoute, ha, hg] at hbg
    · exact ⟨hg, keepOk _ (mem_keepLinks (Array.getElem_mem _) hl (m := true) (fun _ => h12)) x hnet
        ⟨h12, hg, hbn⟩⟩

/-- `edge0_0`'s BGP process. -/
theorem bgp12 {i : Fin N.size} (hi : i.val = 12) {p : BgpProcess} (hp : N.routers[i].bgp = some p) :
    p.redistributionPolicy = some redistName ∧ p.independentNetworkPolicy = none := by
  have h := bgp12Fact_ok i hi
  simp only [bgp12Fact, hp, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- What a router originates from a route of its interface is in its interface. -/
theorem origin_fitsB (i : Fin N.size) (p : BgpProcess) (hp : N.routers[i].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination N.routers[i].config p) (pol : RoutingPolicy)
    (hpol : name.bind N.routers[i].config.routingPolicies.find? = some pol) (x : Route)
    (hx : Iface N.routers[i].index x) (hin : InBlock blk x) :
    FitsOptP blk (IfaceB N.routers[i].index) (Bgp.redistribute N.routers[i].config p pol mech x) := by
  rcases hx with ⟨hg, -, a, ha, -⟩ | ⟨h12, hg, hbn⟩
  · have hb : x.isBgpRoute = true := by simp [Route.isBgpRoute, ha, hg]
    intro y hy
    rw [redistribute_bgp hb] at hy
    cases hy
  · have hi : i.val = 12 := (index_eq i) ▸ h12
    obtain ⟨hr, hn⟩ := bgp12 hi hp
    simp only [bgpOrigination, f_fromRib i, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hr] at hpol
      simp only [Option.bind_some] at hpol
      rw [cfg_eq i, hi] at hpol ⊢
      rw [h12]
      exact fitsOptP_of_triple (redist_keeps p pol hpol x (inBlock_iff.mp hin) hbn hg)
    · rw [hn] at hpol
      cases hpol

theorem fitsOptP_mono {e : EvalM (Option Route)} {P Q : Route → Prop} (h : FitsOptP blk P e)
    (hPQ : ∀ z, P z → Q z) : FitsOptP blk Q e :=
  fun y hy hin => hPQ y (h y hy hin)

/-- The conditions of `step_blockP` on each router. -/
theorem blockRouter (i : Fin N.size) : BlockRouterP N blk Iface M N.routers[i] where
  base := by
    intro y hy hin
    have h := Array.all_eq_true'.mp (f_base i) y hy
    have hn := inBlock_iff.mp hin
    simp only [outsideB, blk, hn, beq_self_eq_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isNone_iff_eq_none] at h
    exact Or.inr ⟨(index_eq i).trans h.1.1, h.1.2, h.2⟩
  statics := f_statics i
  generated := f_generated i
  ospfLocal := f_ospfLocal i
  isisLocal1 := f_isisLocal1 i
  isisLocal2 := f_isisLocal2 i
  ospfOwn := by
    have h := f_ospf i
    unfold OspfOwnP
    split
    · simp_all
    · trivial
  isisOwn := by
    have h := f_isis i
    unfold IsisOwnP
    split
    · simp_all
    · trivial
  bgp := {
    announcements := f_announcements i
    aggregates := fun p hp => by
      have h := f_bgp i
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true] at h
      exact h.1
    origination := fun p hp name mech hnm pol hpol x hx hin =>
      fitsOptP_mono (origin_fitsB i p hp name mech hnm pol hpol x hx hin) fun _ hz => Or.inl hz
    external := by
      intro ip s h
      rw [f_external i] at h
      simp at h
    addPaths := fun l hl _ _ => (link_facts hl).2.1
    generated := fun l hl _ _ => (link_facts hl).2.2.2
    send := fun l hl k hk x hx hin =>
      (send_fitsB i hl hk x hx hin).mono fun _ hz => Or.inl hz }

/-- The invariant of router `v`. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlockP blk (Iface v.val) x

theorem keeps_states (Y : Fin N.size → RouterState) (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (Iface k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact keepsBlockP_empty

theorem quiet_ok (v : Fin N.size) (x : Input) (hx : FatTree.Quiet N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  rw [show x = #[] from hx] at ha
  simp at ha

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv w (Y w)) : Inv v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N step_check v Y x (quiet_ok v x hx)
  rw [heq]
  have h := step_blockP hst (blockRouter v) (keeps_states Y hY _)
    (by intro a ha; rw [show x = #[] from hx] at ha; simp at ha)
    (fun _ _ => keeps_states Y hY _) (fun _ _ => keeps_states Y hY _)
    (fun _ _ => keeps_states Y hY _)
  unfold Inv
  rwa [index_eq] at h

end FatTree.Irregular.K4.Trial
