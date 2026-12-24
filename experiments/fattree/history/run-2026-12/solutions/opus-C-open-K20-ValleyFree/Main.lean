import experiments.fattree.runs.trial.Checks

/-!
# The invariant: every router keeps the destination within its interface

`step_blockP` with the conditions of each router (`BlockRouterP`): the link conditions come from
the solver (`keepOk`), the others from the checks of `Checks.lean`.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Reasoning
open Std.WP

attribute [local irreducible] network snapshot role

/-! ## The checks of each router -/

/-- Router `v`. -/
abbrev rt (v : Fin network.size) : Router := network.routers[v]

theorem getElem!_routers (v : Fin network.size) : network.routers[v.val]! = (rt v) := by
  simp [getElem!_pos, v.isLt]

structure Facts (v : Fin network.size) : Prop where
  cfg : chkCfg v (rt v) = true
  role : chkRole v (rt v) = true
  base : chkBase v (rt v) = true
  loc : chkLocal (rt v) = true
  ext : chkExt (rt v) = true
  links : chkLinks v (rt v) = true
  proc : chkProc v (rt v) = true
  conn : chkConn v (rt v) = true

theorem facts (v : Fin network.size) : Facts v := by
  have h := routerOk_of v
  simp only [routerOk, getElem!_routers, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem network_eq : network = Network.ofSnapshot snapshot (fun _ => true) := by unfold network; rfl

theorem cfg_mem_aux (N : Network) (hN : N = Network.ofSnapshot snapshot (fun _ => true)) (v : Fin N.size) :
    N.routers[v].config ∈ snapshot.configs := by
  subst hN; exact config_mem_of_ofSnapshot snapshot v

/-- A router's configuration is the snapshot's. -/
theorem config_eq (v : Fin network.size) : (rt v).config = configAt snapshot v := by
  have h := (facts v).cfg
  simp only [chkCfg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hu⟩, hn⟩, -⟩ := h
  have hmem : (rt v).config ∈ snapshot.configs := cfg_mem_aux network network_eq v
  rw [configAt_eq, getElem!_pos snapshot.configs v.val hs] at hn ⊢
  rw [getElem!_pos snapshot.configs v.val hs] at hu
  exact config_eq_of_hostname snapshot hmem hs hu hn

theorem index_eq (v : Fin network.size) : (rt v).index = v := by
  have h := (facts v).cfg
  simp only [chkCfg, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem config_eq' {k : Nat} {r : Router} (h : network.routers[k]? = some r) :
    r.config = configAt snapshot k := by
  obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact config_eq ⟨k, hk⟩

theorem origin_iff (v : Fin network.size) : role v = .origin ↔ v.val = originIdx := by
  have h := (facts v).role
  simp only [chkRole, Bool.and_eq_true, beq_iff_eq] at h
  have := h.2
  constructor
  · intro hr; simpa [hr] using this.symm
  · intro hv; simpa [hv, originIdx] using this

/-- The interface of a router other than `edge0_0` holds BGP routes only. -/
theorem bgp_of_P {k : Nat} (hk : role k ≠ .origin) {x : Route} (hx : P k x) : x.bgp.isSome = true := by
  cases hb : x.bgp with
  | some _ => rfl
  | none =>
    exfalso
    have hr : x.asPath.render = "" := by simp [Route.asPath, hb, AsPath.render]
    have hn := regexes_nonempty
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn
    unfold P at hx
    revert hx hk
    cases role k <;> intro hk hx <;> simp only [PR] at hx <;> simp_all

theorem generated_of_P {k : Nat} {x : Route} (hx : P k x) : x.generated = false := by
  unfold P at hx
  revert hx
  cases role k <;> intro hx <;> simp only [PR] at hx <;> simp_all

/-! ## The sessions -/

theorem mem_bgpLinks {v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) :
    l ∈ (network.routers[v.val]?.map (·.bgpLinks.toList)).getD [] := by
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem v.isLt, Option.map_some, Option.getD_some, Array.mem_toList_iff]
  exact hl

theorem keep_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) :
    ∀ e ∈ keepEntries v l, e ∈ keepT.links := by
  intro e he
  simp only [keepT, keepLinks, List.mem_flatMap, List.mem_range]
  exact ⟨v, by simp [v.isLt], l, mem_bgpLinks hl, he⟩

theorem deliv_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) :
    ∀ e ∈ delivEntries v l, e ∈ delivT.links := by
  intro e he
  simp only [delivT, delivLinks, List.mem_flatMap, List.mem_range]
  exact ⟨v, by simp [v.isLt], l, mem_bgpLinks hl, he⟩

/-- What the candidates of a router satisfy: its interface, and BGP attributes. -/
def PB (k : Nat) (z : Route) : Prop := P k z ∧ z.bgp.isSome = true

theorem send_fits {v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (PB v) k l.session.reverse (rt v).config l.session x := by
  have hnet : x.network = FatTree.dst := by simpa [InBlock, blk] using hin
  rw [config_eq v]
  apply sendFitsP_of_main (config_eq' hk)
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some _ =>
      have hvc := keepOk _ (keep_mem hl _ (List.mem_cons_self ..)) x (fun _ h => by cases h; exact hnet)
        ⟨hx, by simp [hb]⟩
      exact triple_mono hvc fun o h z hz => h z hz
  · intro hnb
    refine ⟨generated_of_P hx, ?_⟩
    have hbn : x.bgp = none := by
      have hg := generated_of_P hx
      simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true] at hnb
      simpa using hnb
    by_cases ho : role l.sender = .origin
    · have hmem : ({ sender := l.sender, receiver := v, session := l.session, main := true, label := (role l.sender, role v, true) } : LinkSpec KLabel) ∈ keepEntries v l := by
        simp [keepEntries, ho]
      have hvc := keepOk _ (keep_mem hl _ hmem) x (fun _ h => by cases h; exact hnet)
        ⟨by simpa [P, ho] using hx, by simp [hbn]⟩
      exact triple_mono hvc fun o h z hz => h z hz
    · exact absurd (bgp_of_P ho hx) (by simp [hbn])

/-! ## The origination at `edge0_0` -/

theorem redist_origin {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x : Route} (ht : resolvePolicy (ciOf c) pol = treeO)
    (hx : x.network = FatTree.dst) (hb : x.isBgpRoute = false) :
    Staged.Holds (Bgp.redistribute c p pol mech x)
      (fun o => match o with
        | some y => PR .origin y ∧ y.bgp.isSome = true ∧ y.network = FatTree.dst
        | none => #[RoutingProtocol.aggregate, .bgp, .ibgp].contains x.protocol = true)
      (fun _ => False) := by
  apply redistribute_holds hx hb
  rw [ht]
  simp only [treeO, Tree.vcAcc, Tree.vc, Act.apply, Cond.holds]
  refine ⟨fun h => by simpa using h, fun _ => ?_⟩
  -- The output of the policy: the attributes the origination gives, whatever the route.
  simp [PR, Route.modifyBgp, Bgp.fromMainRib, Route.asPath, Route.communities, hx,
    LeanBatfish.CommunitySet.contains_empty, AsPath.render]

/-! ## The conditions of each router, and the invariant -/

/-- What peers outside the network announce: anything. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => True

theorem fits_origination (v : Fin network.size) {p : BgpProcess} (hp : (rt v).bgp = some p)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination (rt v).config p)
    {pol : RoutingPolicy} (hpol : name.bind (rt v).config.routingPolicies.find? = some pol)
    {x : Route} (hxin : InBlock blk x) :
    FitsOptP blk (PB v) (Bgp.redistribute (rt v).config p pol mech x) := by
  have hnet : x.network = FatTree.dst := by simpa [InBlock, blk] using hxin
  have hc := (facts v).proc
  simp only [chkProc, hp, Bool.and_eq_true, List.all_eq_true] at hc
  have ho := hc.2 (name, mech) hnm
  simp only [chkOrig, hpol] at ho
  intro y hy _
  split at ho
  · rename_i hv
    have ht : resolvePolicy (ciOf (rt v).config) pol = treeO := by simpa using ho
    have hv : v.val = originIdx := by simpa using hv
    by_cases hb : x.isBgpRoute = true
    · rw [redistribute_bgpRoute hb] at hy; cases hy
    · have h := redist_origin (p := p) (mech := mech) ht hnet (by simpa using hb)
      rw [hy] at h
      have hr : role v = .origin := (origin_iff v).mpr hv
      exact ⟨by simpa [P, hr] using h.1, h.2.1⟩
  · exact (redistribute_none ho hnet hy).elim

theorem brp (v : Fin network.size) : BlockRouterP network blk P M (rt v) := by
  have hf := facts v
  have hidx := index_eq v
  have hloc := hf.loc
  simp only [chkLocal, Bool.and_eq_true, Option.isNone_iff_eq_none] at hloc
  obtain ⟨⟨⟨⟨⟨⟨⟨hstat, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, hann⟩ := hloc
  have hproc := hf.proc
  have hlinks := hf.links
  simp only [chkLinks, List.all_eq_true, Array.all_eq_true'] at hlinks
  refine ⟨?_, hstat, hgen, hol, hi1, hi2, ?_, ?_, ?_⟩
  · -- The configured routes: outside the block, but for `edge0_0`'s connected route.
    intro y hy hyin
    have hb := hf.base
    simp only [chkBase, Array.all_eq_true'] at hb
    have := hb y hy
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨hv, hnone⟩, hng⟩
    · exact absurd hyin (by simp [InBlock, h])
    · have hr : role v = .origin := (origin_iff v).mpr hv
      rw [hidx]
      simp [P, hr, PR, Route.asPath, Route.communities, hnone, hng,
        LeanBatfish.CommunitySet.contains_empty, AsPath.render]
  · unfold OspfOwnP
    split
    · rename_i p pol hp _
      exact absurd (hospf.symm.trans hp) (by simp)
    · trivial
  · unfold IsisOwnP
    split
    · rename_i p pol hp _
      exact absurd (hisis.symm.trans hp) (by simp)
    · trivial
  · refine ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [chkProc, hp, Bool.and_eq_true] at hproc
      exact hproc.1.1
    · intro p hp name mech hnm pol hpol x _ hxin y hy hyin
      rw [hidx]
      exact (fits_origination v hp hnm hpol hxin y hy hyin).1
    · intro ip s hs x _ hxin y hy
      have he := hf.ext
      simp only [chkExt, Array.all_eq_true'] at he
      exact (import_none_of_rejects (he _ hs) (by simpa [InBlock, blk] using hxin) hy).elim
    · intro l hl k _
      have := hlinks l hl
      simp only [chkLink, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2
    · intro l hl k _
      have := hlinks l hl
      simp only [chkLink, Bool.and_eq_true] at this
      exact this.1.2
    · intro l hl k hk x hx hxin
      rw [hidx]
      exact (send_fits hl hk hx hxin).mono fun z h => h.1

/-- The invariant of a router: it keeps the destination within its interface. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v) x

theorem states_gen (N : Network) (Y : Fin N.size → RouterState) (Q : Nat → RouterState → Prop)
    (hY : ∀ w : Fin N.size, Q w (Y w)) (h0 : ∀ k, Q k {}) (k : Nat) : Q k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact h0 k

theorem states_keeps {Y : network.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) :=
  states_gen network Y (fun k x => KeepsBlockP blk (P k) x) hY (fun _ => keepsBlockP_empty) k

theorem open_nextHop {v : Fin network.size} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]
  rfl

theorem update_eq (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : FatTree.Open network v x) :
    ∃ st, (rt v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network step_check v Y x (open_nextHop hx)

theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  rw [heq]
  have := step_blockP hst (brp v) (by rw [index_eq]; exact states_keeps hY v)
    (fun _ _ _ => trivial) (fun l _ => states_keeps hY l.sender) (fun l _ => states_keeps hY l.sender)
    (fun l _ => states_keeps hY l.sender)
  rw [index_eq] at this
  exact this

end FatTree.Open.K20.Proof
