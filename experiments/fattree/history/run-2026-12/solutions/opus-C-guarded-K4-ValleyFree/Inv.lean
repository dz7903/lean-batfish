import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Decode

/-!
# The invariant: every router keeps the block in its interface (`KeepsBlockP`)

The conditions of `BlockRouterP`: those about routes from the solver (`links_vc`,
`origin_keep`), the others from the structure (`Facts`).
-/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-! ## The conditions of the links -/

theorem spec_mem (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {s : LinkSpec Label} (hs : s ∈ specsOf v.val l) :
    s ∈ table.links := by
  show s ∈ linkSpecs
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, List.mem_flatMap.mpr ⟨l, ?_, hs⟩⟩
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

theorem keep_triple (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {x : Route} (hP : P l.sender x) (hb : x.bgp.isSome = true) (hnet : x.network = FatTree.dst) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∀ z, o = some z → P v.val z ∧ z.bgp.isSome = true) (fun _ => True) :=
  links_vc (keepSpec v.val l)
    (spec_mem v hl (by simp [specsOf])) x (fun _ h => by cases h; exact hnet) ⟨hP, hb⟩

theorem keepMain_triple (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h12 : l.sender = 12) {x : Route} (hP : P l.sender x) (hb : x.bgp.isNone = true)
    (hnet : x.network = FatTree.dst) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => ∀ z, o = some z → P v.val z ∧ z.bgp.isSome = true) (fun _ => True) :=
  links_vc (keepMainSpec v.val l)
    (spec_mem v hl (by simp [specsOf, h12])) x (fun _ h => by cases h; exact hnet) ⟨hP, hb⟩

theorem deliver_triple (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hd : deliverPairs.contains (l.sender, v.val) = true) {x : Route} (hP : P l.sender x)
    (hb : x.bgp.isSome = true) (hnet : x.network = FatTree.dst) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session x) True
      (fun o => o.isSome = true ∧ o.map (·.nextHop) = some (.ip l.session.remoteIp))
      (fun _ => False) :=
  links_vc (deliverSpec v.val l)
    (spec_mem v hl (by simp [specsOf]; exact Or.inr (Or.inr (by simpa using hd)))) x (fun _ h => by cases h; exact hnet) ⟨hP, hb⟩

/-! ## Interfaces -/

theorem empty_not_mem {n : Nat} (hn : n ≠ 12) : "" ∉ strsOf n := by
  unfold strsOf; split <;> simp_all

/-- Outside `edge0_0`, a route of an interface is a BGP route. -/
theorem isBgp_of_P {n : Nat} (hn : n ≠ 12) {x : Route} (h : P n x) : x.isBgpRoute = true := by
  have hs := strs_of_P₀ h.1
  have hg := h.2.2.2.1
  cases hb : x.bgp with
  | none =>
    have : x.asPath = #[] := by simp [Route.asPath, hb]
    rw [this] at hs
    exact absurd hs (empty_not_mem hn)
  | some a => simp [Route.isBgpRoute, hb, hg]

/-! ## The conditions of a router -/

structure Plain (r : Router) : Prop where
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  statics : r.conditionalStatics = #[]
  generated : r.vrf.generatedRoutes = #[]
  ospfLocal : r.ospfLocal = #[]
  isisLocal1 : r.isisLocal1 = #[]
  isisLocal2 : r.isisLocal2 = #[]
  announcements : r.announcements = #[]
  externalPeers : r.externalPeers = #[]
  exportBgpFromBgpRib : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[]

theorem plain' (i : Fin network.size) : Plain network.routers[i] := by
  have h := plain i
  simp only [plainB, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Array.all_eq_true', Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, fun l hl => ?_⟩
  · split at h13
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h13
      exact ⟨p, hp, h13.1, h13.2⟩
    · cases h13
  · have := h14 l hl
    first | exact this | simpa using this

def M : Nat → Ip → Route → Prop := fun _ _ _ => False

/-- The interface, for candidates: with BGP attributes. -/
def Pc (i : Nat) (z : Route) : Prop := P i z ∧ z.bgp.isSome = true

theorem origination (i : Fin network.size) :
    ∀ p, network.routers[i].bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination network.routers[i].config p →
      ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
      ∀ x, P network.routers[i].index x → InBlock block x →
        FitsOptP block (Pc network.routers[i].index) (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro p hp name mech hm pol hpol x hx hin
  rw [index_eq] at hx ⊢
  by_cases hbx : x.isBgpRoute = true
  · rw [redistribute_bgp hbx]; intro y hy; cases hy
  by_cases h12 : i.val = 12
  · have hi : i = i12 := Fin.ext h12
    subst hi
    obtain ⟨p', hp', hid, hadm, hred, hind⟩ := bgp12
    rw [hp'] at hp; cases hp
    have hexp := (plain' i12).exportBgpFromBgpRib
    simp only [bgpOrigination, hexp, ↓reduceIte, hred, hind, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some] at hpol
      rw [config_eq] at hpol ⊢
      have hb : x.bgp = none := by
        cases hb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hx.2.2.2.1] at hbx
      have hnet : x.network = FatTree.dst := by simpa [InBlock, block] using hin
      have ht := origin_keep _ hid hadm pol hpol x hx hnet hb
      intro y hy _
      exact LeanBatfish.Model.of_triple ht hy y rfl
    · simp at hpol
  · exact absurd (isBgp_of_P h12 hx) hbx


theorem sender_router (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    ∃ h : l.sender < network.size, k = network.routers[l.sender] := by
  have hlt := (senders_lt i l hl).1
  rw [Array.getElem?_eq_getElem hlt] at hk
  exact ⟨hlt, (Option.some.inj hk).symm⟩

theorem send (i : Fin network.size) : ∀ l ∈ network.routers[i].bgpLinks, ∀ k,
    network.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock block x →
    SendFitsP block (Pc network.routers[i].index) k l.session.reverse network.routers[i].config
      l.session x := by
  intro l hl k hk x hx hin
  rw [index_eq, config_eq i]
  obtain ⟨hlt, rfl⟩ := sender_router i hl hk
  have hkc := config_eq ⟨l.sender, hlt⟩
  have hnet : x.network = FatTree.dst := by simpa [InBlock, block] using hin
  refine sendFitsP_of_main hkc ?_ ?_
  · cases hb : x.bgp.isSome with
    | true => exact keep_triple i hl hx hb hnet
    | false => exact triple_bgp_none (by simpa using hb)
  · intro hnb
    by_cases h12 : l.sender = 12
    · have hg : x.generated = false := hx.2.2.2.1
      refine ⟨hg, ?_⟩
      have hnone : x.bgp.isNone = true := by
        cases hb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hg] at hnb
      exact keepMain_triple i hl h12 hx hnone hnet
    · exact absurd (isBgp_of_P h12 hx) (by simp [hnb])

theorem blockRouter (i : Fin network.size) : BlockRouterP network block P M network.routers[i] := by
  have hp := plain' i
  obtain ⟨p, hbgp, hagg, _⟩ := hp.bgp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy hin
    obtain ⟨h12, hb, hg, -⟩ := base_block i y hy hin
    rw [index_eq, h12]
    simp only [P, P₀, Route.asPath, Route.communities, hb, hg, Option.map_none, Option.getD_none,
      ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_true]
    exact ⟨⟨rfl, LeanBatfish.CommunitySet.contains_empty _⟩, LeanBatfish.CommunitySet.contains_empty _, LeanBatfish.CommunitySet.contains_empty _⟩
  · rw [hp.statics]; simp
  · rw [hp.generated]; simp
  · rw [hp.ospfLocal]; simp
  · rw [hp.isisLocal1]; simp
  · rw [hp.isisLocal2]; simp
  · have h := hp.ospf; simp only [Fin.getElem_fin] at h; simp [OspfOwnP, h]
  · have h := hp.isis; simp only [Fin.getElem_fin] at h; simp [IsisOwnP, h]
  · exact {
      announcements := by rw [hp.announcements]; simp
      aggregates := by intro p' hp'; rw [hbgp] at hp'; cases hp'; rw [hagg]; simp
      origination := fun p hp name mech hm pol hpol x hx hin y hy hyin =>
        (origination i p hp name mech hm pol hpol x hx hin y hy hyin).1
      external := by intro ip s h; rw [hp.externalPeers] at h; simp at h
      addPaths := by intro l hl _ _; exact (hp.links l hl).1
      generated := by intro l hl _ _; rw [(hp.links l hl).2]; simp
      send := fun l hl k hk x hx hin => (send i l hl k hk x hx hin).mono fun z h => h.1 }

theorem states_eq (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

/-- **One update keeps the invariant.** -/
theorem inv_step (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w.val) (Y w)) {st : RouterState}
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    KeepsBlockP block (P i.val) st := by
  have hp := plain' i
  have := step_blockP (M := M) (P := P) h (blockRouter i)
    (by rw [index_eq, states_eq]; exact hY i) (by simp)
    (by rw [hp.ospfLinks]; simp) (by rw [hp.isisLinks]; simp)
    (by
      intro l hl
      have hlt := (senders_lt i l hl).1
      have := states_eq Y ⟨l.sender, hlt⟩
      simp only at this
      rw [this]; exact hY _)
  rwa [index_eq] at this

end FatTree.Guarded.K4.VF
