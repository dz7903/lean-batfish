import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Render
import experiments.fattree.runs.trial.Update

/-!
# The invariant and the converges-before graph, for a network that meets `Facts`

Everything here is stated for any network `N` that meets `Facts N`: facts about its
configurations checked by evaluation (`routerFacts`, the tables of the interfaces), and the
verification conditions of its links and of `edge0_0`'s origination, which the solver proves
for the fat tree (`Solution.lean` gives them for `network`).

* **Invariant** (`Inv`): every router keeps the block of the destination in its interface
  (`KeepsBlockP block (Iface i)`). Updates keep it by `step_blockP`.
* **Converged predicates** (`Q`): `conn`, the main RIB resolves the addresses of the router's
  BGP neighbors (and `edge0_0`'s holds its connected subnet); `sel`, the router selects a
  route for the destination that it advertises (active in its main RIB, or its own).
* **CB-roots**: `conn` at every router (connected subnets win the main RIB); `sel` at
  `edge0_0`, from its `conn` (it originates the destination).
* **CB-edges**: along each link that delivers (label `deliver`), from `sel` at the sender to
  `sel` at the receiver, given `conn` at the receiver.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Smt Std.WP
open LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Reasoning

attribute [local irreducible] roles kinds paths e00

/-! ## The facts a network must meet -/

/-- The roles and kinds of the interfaces agree, and only `edge0_0` is an origin. -/
def kindFact (i : Nat) : Bool :=
  match roleOf i, kindOf i with
  | .e00, .origin => i == e00 && pathsOf i == [""]
  | .a0, .up | .core, .up | .agg, .down | .e0, .edge | .edge, .edge => i != e00
  | _, _ => false

/-- What router `i` of `N` satisfies: facts about the literals of its configuration and
sessions, and the agreement of the tables of the interfaces. -/
def routerFacts (N : Network) (i : Nat) (r : Router) : Bool :=
  r.index == i && r.ospf.isNone && r.isis.isNone && kindFact i &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) && r.isisLocal2.all (outsideB block ·.network) &&
  r.announcements.all (outsideB block ·.network) &&
  r.externalPeers.isEmpty && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
   | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
   | none => false) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && l.sender != i &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any (fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)) &&
  r.base.all (fun y => outsideB block y.network ||
    (i == e00 && y.bgp.isNone && !y.generated && y.protocol == .connected)) &&
  (i != e00 || (r.base.any (fun c => c.network == FatTree.dst && c.admin == 0 && c.metric == 0 &&
      !c.nonRouting && c.bgp.isNone && !c.generated && c.protocol == .connected) &&
    r.bgpLinks.all (fun l => roleOf l.sender == .a0)))

/-- Upward, then downward: a check of `UpThenDown`. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

/-- The tiers along a path of single ASes `l` (from the last AS, the origin, to the first)
followed by router `i`'s. -/
def tiersOf (N : Network) (i : Fin N.size) (l : List Nat) : Option (List Nat) := do
  let ts ← l.reverse.mapM (FatTree.tierOfAs N)
  let t ← FatTree.tier (FatTree.hostOf N i)
  pure (ts ++ [t])

/-- The path `l` at router `i` is valley-free. -/
def vfCheck (N : Network) (i : Fin N.size) (l : List Nat) : Bool :=
  match tiersOf N i l with
  | some ts => upThenDownB ts
  | none => false

/-- The AS numbers of a rendering. -/
def parseNums (s : String) : List Nat :=
  if s = "" then [] else (s.splitOn " ").map String.toNat!

/-- The indices of the converged predicates. -/
inductive Idx | conn | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The CB-roots: `conn` everywhere, `sel` at `edge0_0`. -/
def roots (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    (if h : e00 < N.size then [{ router := ⟨e00, h⟩, own := [.conn], concl := .sel }] else [])

/-- The CB-edges: along the links that deliver. -/
def edges (N : Network) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    (N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size ∧ l.sender ≠ v.val ∧ (labelOf l.sender v).mode = .deliver then
        some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none)

/-- The name of `edge0_0`'s redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- **The facts**: by evaluation, and the conditions the solver proves. -/
structure Facts (N : Network) : Prop where
  router : ∀ i (h : i < N.size), routerFacts N i N.routers[i] = true
  step : N.stepCheck = true
  e00_lt : e00 < N.size
  /-- The links (solver). -/
  vc : ∀ v (hv : v < N.size), ∀ l ∈ N.routers[v].bgpLinks, ∀ (hu : l.sender < N.size) (r : Route),
    r.network = FatTree.dst → Pre (labelOf l.sender v) r →
    Triple (Smt.transfer N.routers[l.sender].config N.routers[v].config l.session r) True
      (Post (labelOf l.sender v) l.session.remoteIp) (Err (labelOf l.sender v))
  /-- The direct exports of `edge0_0`'s main RIB (solver). -/
  vcMain : ∀ v (hv : v < N.size), ∀ l ∈ N.routers[v].bgpLinks, l.sender = e00 → ∀ r : Route,
    r.network = FatTree.dst → Pre (mainLabelOf v) r →
    Triple (Smt.transferMain (N.routers[e00]'e00_lt).config N.routers[v].config l.session r) True
      (Post (mainLabelOf v) l.session.remoteIp) (Err (mainLabelOf v))
  bgpE00 : ((N.routers[e00]'e00_lt).bgp.map fun p =>
    (p.redistributionPolicy, p.independentNetworkPolicy)) = some (some redistName, none)
  polE00 : ((N.routers[e00]'e00_lt).config.routingPolicies.find? redistName).isSome = true
  /-- `edge0_0`'s origination (solver). -/
  origin : ∀ p pol, (N.routers[e00]'e00_lt).config.routingPolicies.find? redistName = some pol →
    ∀ x : Route, x.network = FatTree.dst → x.bgp = none → x.generated = false →
    x.protocol = .connected →
    Triple (Bgp.redistribute (N.routers[e00]'e00_lt).config p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ IfaceK .originBgp [""] z) (fun _ => False)
  /-- The renderings of the interfaces are valley-free paths. -/
  vf : ∀ i (h : i < N.size), (pathsOf i).all (fun s =>
    s == renderNums (parseNums s) && vfCheck N ⟨i, h⟩ (parseNums s)) = true
  /-- The CB-graph connects `sel` at every router. -/
  conn : ∀ v : Fin N.size, (v, Idx.sel) ∈ closure (roots N) (edges N) 8

/-! ## The interfaces -/

theorem inBlock_iff {x : Route} : InBlock block x ↔ x.network = FatTree.dst := by
  simp [InBlock, block]

theorem kind_e00 {u : Nat} (hk : kindFact u = true) (hr : roleOf u = .e00) :
    kindOf u = .origin ∧ u = e00 ∧ pathsOf u = [""] := by
  unfold kindFact at hk
  split at hk
  · rename_i h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨h2, hk.1, hk.2⟩
  all_goals simp_all

theorem kind_cases {u : Nat} (hk : kindFact u = true) :
    (u = e00 ∧ roleOf u = .e00 ∧ kindOf u = .origin ∧ pathsOf u = [""]) ∨
    (u ≠ e00 ∧ roleOf u ≠ .e00 ∧ (kindOf u = .up ∨ kindOf u = .down ∨ kindOf u = .edge)) := by
  unfold kindFact at hk
  split at hk
  · rename_i h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact Or.inl ⟨hk.1, h1, h2, hk.2⟩
  all_goals simp_all

/-- What an interface says. -/
theorem iface_cases {i : Nat} (hk : kindFact i = true) {x : Route} (h : Iface i x) :
    (i = e00 ∧ x.bgp = none ∧ x.generated = false ∧ x.protocol = .connected) ∨
    (x.generated = false ∧ ∃ a, x.bgp = some a ∧ a.asPath.render ∈ pathsOf i) := by
  unfold Iface at h
  rcases kind_cases hk with ⟨he, _, hko, _⟩ | ⟨_, _, hko | hko | hko⟩ <;> rw [hko] at h <;>
    simp only [IfaceK] at h
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, a, h2, h3, _⟩
    · exact Or.inl ⟨he, h1, h2, h3⟩
    · exact Or.inr ⟨h1, a, h2, h3⟩
  · obtain ⟨_, h1, a, h2, h3, _⟩ := h; exact Or.inr ⟨h1, a, h2, h3⟩
  · obtain ⟨_, h1, a, h2, h3, _⟩ := h; exact Or.inr ⟨h1, a, h2, h3⟩
  · obtain ⟨_, h1, a, h2, h3⟩ := h; exact Or.inr ⟨h1, a, h2, h3⟩

theorem iface_nonRouting {i : Nat} (hk : kindFact i = true) (hi : i ≠ e00) {x : Route}
    (h : Iface i x) : x.nonRouting = false := by
  unfold Iface at h
  rcases kind_cases hk with ⟨he, _⟩ | ⟨_, _, hko | hko | hko⟩
  · exact absurd he hi
  all_goals rw [hko] at h; exact h.1

/-- The interface of the sender gives the precondition of a link. -/
theorem pre_of {u : Nat} (v : Nat) (hk : kindFact u = true) {r : Route} (h : Iface u r)
    (hb : ∃ a, r.bgp = some a) : Pre (labelOf u v) r := by
  unfold labelOf
  split
  · rename_i hu _
    obtain ⟨hko, -, -⟩ := kind_e00 hk hu
    unfold Iface at h; rw [hko] at h
    simp only [Pre, IfaceK] at h ⊢
    rcases h with ⟨h1, -⟩ | h
    · obtain ⟨a, ha⟩ := hb; rw [h1] at ha; cases ha
    · exact h
  all_goals first
    | exact h
    | (obtain ⟨a, ha⟩ := hb; exact ⟨a, ha⟩)

theorem labelOf_mode_ne_keep (u v : Nat) : (labelOf u v).mode ≠ .keep := by
  unfold labelOf; split <;> simp

theorem labelOf_deliver {u v : Nat} (h : (labelOf u v).mode = .deliver) :
    (labelOf u v).postK = kindOf v ∧ (labelOf u v).postS = pathsOf v ∧ roleOf v ≠ .e00 := by
  unfold labelOf at h ⊢; split <;> simp_all

/-- What the postcondition of a link gives about what gets through. -/
theorem post_keep {u v : Nat} {t : EvalM (Option Route)} {ip : Ip} {Q : Route → Prop}
    (ht : Triple t True (Post (labelOf u v) ip) (Err (labelOf u v)))
    (hQ : (labelOf u v).mode = .deliver → ∀ z, Iface v z → Q z) :
    Triple t True (fun o => ∀ z, o = some z → Q z) (fun _ => True) := by
  cases hm : (labelOf u v).mode with
  | deliver =>
    obtain ⟨hk, hs, -⟩ := labelOf_deliver hm
    simp only [Post, Err, hm, hk, hs] at ht
    exact triple_weaken ht fun z hz => hQ hm z hz.2
  | block =>
    simp only [Post, Err, hm] at ht
    exact triple_mono ht fun o ho z hz => by subst ho; cases hz
  | keep => exact absurd hm (labelOf_mode_ne_keep u v)

/-! ## The facts of one router -/

variable {N : Network}

theorem getElem_idx_eq {α : Type} {a : Array α} {i j : Nat} (h : i = j) (hi : i < a.size) :
    a[i]'hi = a[j]'(h ▸ hi) := by subst h; rfl

/-- `routerFacts`, unpacked. -/
theorem rf (hF : Facts N) {i : Nat} (h : i < N.size) :
    N.routers[i].index = i ∧ N.routers[i].ospf = none ∧ N.routers[i].isis = none ∧
    kindFact i = true ∧
    N.routers[i].conditionalStatics.all (outsideB block ·.network) = true ∧
    N.routers[i].vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    N.routers[i].ospfLocal.all (outsideB block ·.network) = true ∧
    N.routers[i].isisLocal1.all (outsideB block ·.network) = true ∧
    N.routers[i].isisLocal2.all (outsideB block ·.network) = true ∧
    N.routers[i].announcements.all (outsideB block ·.network) = true ∧
    N.routers[i].externalPeers.isEmpty = true ∧ N.routers[i].config.exportBgpFromBgpRib = true ∧
    (match N.routers[i].bgp with
     | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
     | none => false) = true ∧
    (∀ l ∈ N.routers[i].bgpLinks, l.sender < N.size ∧ l.sender ≠ i ∧
      l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
      ∃ c ∈ N.routers[i].base, c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧
        c.nonForwarding = false ∧ c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩) ∧
    (∀ y ∈ N.routers[i].base, outsideB block y.network = true ∨
      (i = e00 ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected)) ∧
    (i = e00 → (∃ c ∈ N.routers[i].base, c.network = FatTree.dst ∧ c.admin = 0 ∧ c.metric = 0 ∧
      c.nonRouting = false ∧ c.bgp = none ∧ c.generated = false ∧ c.protocol = .connected) ∧
      ∀ l ∈ N.routers[i].bgpLinks, roleOf l.sender = .a0) := by
  have := hF.router i h
  simp only [routerFacts, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.all_eq_true', Array.any_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none, and_assoc] at this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := this
  refine ⟨h1, h2, h3, h4, Array.all_eq_true'.mpr h5, Array.all_eq_true'.mpr h6,
    Array.all_eq_true'.mpr h7, Array.all_eq_true'.mpr h8, Array.all_eq_true'.mpr h9,
    Array.all_eq_true'.mpr h10, h11, h12, h13, fun l hl => ?_, h15, fun he => ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := h14 l hl
    exact ⟨a, b, c, Array.all_eq_true'.mpr d, e⟩
  · rcases h16 with h16 | h16
    · exact absurd he h16
    · exact h16

theorem iface_e00_of {z : Route} (hz : IfaceK .originBgp [""] z) (hk : kindFact e00 = true) :
    Iface e00 z := by
  rcases kind_cases hk with ⟨_, _, hko, hp⟩ | ⟨hne, _⟩
  · unfold Iface; rw [hko, hp]; exact Or.inr hz
  · exact absurd rfl hne

/-! ## The invariant -/

/-- **The invariant** of router `v`: it keeps the destination's block in its interface. -/
def Inv (N : Network) (v : Fin N.size) (X : RouterState) : Prop := KeepsBlockP block (Iface v) X

theorem keeps_states {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlockP block (Iface k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

/-- What a neighbor sends over a link fits the receiver's interface (or any `Q` that the
receiver's interface implies, over the links that deliver and from `edge0_0`). -/
theorem send_fits (hF : Facts N) {v : Nat} (hv : v < N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k) {x : Route}
    (hx : Iface l.sender x) (hin : InBlock block x) {Q : Route → Prop}
    (hQ : ((labelOf l.sender v).mode = .deliver ∨ l.sender = e00) → ∀ z, Iface v z → Q z) :
    SendFitsP block Q k l.session.reverse N.routers[v].config l.session x := by
  have hu : l.sender < N.size := ((rf hF hv).2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl).1
  have hkk : k = N.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hu] at hk; exact (Option.some.inj hk).symm
  subst hkk
  have hnet := inBlock_iff.mp hin
  have hkf : kindFact l.sender = true := (rf hF hu).2.2.2.1
  refine sendFitsP_of_main rfl ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact post_keep (hF.vc v hv l hl hu x hnet (pre_of v hkf hx ⟨a, hb⟩))
        (fun hm => hQ (Or.inl hm))
  · intro hbgp
    rcases iface_cases hkf hx with ⟨he, hb, hg, hp⟩ | ⟨hg, a, hb, _⟩
    · refine ⟨hg, ?_⟩
      have ht := hF.vcMain v hv l hl he x hnet (show IfaceK .noBgp [] x from ⟨hb, hg, hp⟩)
      simp only [Post, Err, mainLabelOf] at ht
      rw [getElem_idx_eq he hu]
      exact triple_mono ht (fun o h z hz => hQ (Or.inr he) z (h z hz))
    · exfalso; simp [Route.isBgpRoute, hb, hg] at hbgp

/-- The conditions of `step_blockP` on router `i`. -/
theorem brp (hF : Facts N) (i : Fin N.size) :
    BlockRouterP N block (fun k => Iface k) (fun _ _ _ => False) N.routers[i] := by
  show BlockRouterP N block (fun k => Iface k) (fun _ _ _ => False) (N.routers[i.val]'i.isLt)
  obtain ⟨hidx, hospf, hisis, hkf, hst, hgen, hol, hi1, hi2, hann, hext, hexp, hbgp, hlinks,
    hbase, he00⟩ := rf hF i.isLt
  refine ⟨?_, hst, hgen, hol, hi1, hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    rw [hidx]
    rcases hbase y hy with h | ⟨he, hb, hg, hp⟩
    · exact absurd hin (outside_of_outsideB h)
    · rcases kind_cases hkf with ⟨_, _, hko, _⟩ | ⟨hne, _⟩
      · unfold Iface; rw [hko]; exact Or.inl ⟨hb, hg, hp⟩
      · exact absurd he hne
  · simp [OspfOwnP, hospf]
  · simp [IsisOwnP, hisis]
  · refine ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hp] at hbgp
      simp only [Bool.and_eq_true] at hbgp
      exact hbgp.1
    · intro p hp name mech hnm pol hpol x hx hin
      rw [hidx] at hx ⊢
      rcases iface_cases hkf hx with ⟨he, hb, hg, hpr⟩ | ⟨hg, a, hb, _⟩
      · have hcfg := getElem_idx_eq (a := N.routers) he i.isLt
        have hE := hF.bgpE00
        rw [← hcfg, hp] at hE
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
        unfold bgpOrigination at hnm
        rw [hexp] at hnm
        simp only [ite_true, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hE.1] at hpol
          simp only [Option.bind_some] at hpol
          have ht := hF.origin p pol (by rw [← hcfg]; exact hpol) x (inBlock_iff.mp hin) hb hg hpr
          rw [← hcfg] at ht
          refine fitsOptP_of_triple (triple_weaken ht fun z hz => ?_)
          rw [show (i : Nat) = e00 from he]
          exact iface_e00_of hz (he ▸ hkf)
        · rw [hE.2] at hpol
          simp at hpol
      · intro y hy
        rw [redistribute_bgp (by simp [Route.isBgpRoute, hb, hg])] at hy
        cases hy
    · intro ip s hs
      simp only [Array.isEmpty_iff] at hext
      rw [hext] at hs
      simp at hs
    · intro l hl k _
      exact (hlinks l hl).2.2.1
    · intro l hl k _
      exact (hlinks l hl).2.2.2.1
    · intro l hl k hk x hx hin
      rw [hidx]
      exact send_fits hF i.isLt hl hk hx hin fun _ z hz => hz

/-- **Updates keep the invariant.** -/
theorem inv_update (hF : Facts N) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv N w (Y w)) : Inv N v (N.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hF.step v Y x (by rw [hx]; simp)
  rw [hupd]
  have h := step_blockP hst (brp hF v) (keeps_states hY _) (by intro a ha; rw [hx] at ha; simp at ha)
    (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  rw [show N.routers[v].index = v.val from (rf hF v.isLt).1] at h
  exact h

/-! ## The converged predicates -/

/-- **The converged predicates.** `conn`: the main RIB resolves the addresses of the router's
BGP neighbors, and `edge0_0`'s holds its connected subnet. `sel`: the router selects a BGP route
for the destination that it advertises: active in its main RIB, or originated by itself. -/
def Q (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, X => (∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
    (v.val = e00 → ∃ c ∈ X.main, c.network = FatTree.dst ∧ c.bgp = none ∧ c.generated = false ∧
      c.protocol = .connected)
  | .sel, X => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ (∃ a, r.bgp = some a) ∧
      ((Rib.ofRoutes X.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self)

theorem states_eq {Y : Fin N.size → RouterState} {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-- **CB-root `conn`**: every update puts the connected subnets in the main RIB. -/
theorem root_conn (hF : Facts N) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) : Q N v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hF.step v Y x (by rw [hx]; simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hbase : ∀ c ∈ N.routers[v].base, c.nonRouting = false → c.admin = 0 → c.metric = 0 →
      c ∈ st.main := fun c hc h1 h2 h3 => by
    rw [hmain]
    exact mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc))))) h1 h2 h3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlinks, -, he00⟩ := rf hF v.isLt
  refine ⟨fun l hl => ?_, fun he => ?_⟩
  · obtain ⟨_, _, _, _, c, hc, h1, h2, h3, h4, h5⟩ := hlinks l hl
    have hcm := hbase c hc h3 h1 h2
    rw [hmain] at hcm ⊢
    exact resolvable_mainRib hcm h4 (by decide) h5
  · obtain ⟨⟨c, hc, h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := he00 he
    exact ⟨c, hbase c hc h4 h2 h3, h1, h5, h6, h7⟩

/-- An originated route gives a candidate for its prefix. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    obtain ⟨ws, hws⟩ : ∃ ws, Router.collect old.main.toList (fun x => do
        return (← Bgp.redistribute r.config p pol mech x).toArray) = .ok ws := by
      obtain ⟨zs, hzs⟩ := collect_each horig (by simpa [bgpOrigination] using hnm)
      simp only [hpol] at hzs
      exact ⟨zs, hzs⟩
    refine collect_mem horig (x := (name, mech)) (by simpa [bgpOrigination] using hnm) ?_
      (collect_mem hws (Array.mem_toList_iff.mpr hx) (zs := #[z])
        (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp))
    simp only [hpol]
    exact hws
  obtain ⟨y, hy, hyn⟩ := localBest_network p hzo
  obtain ⟨y', hy', hyk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := y) (by simp [hy])
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, hyn]

/-- Redistribution at router `i`: only `edge0_0`'s connected subnet gives a route, one of
`edge0_0`'s interface (solver: `Facts.origin`). -/
theorem origination_fits (hF : Facts N) (i : Fin N.size) {Q : Route → Prop}
    (hQ : i.val = e00 → ∀ z, IfaceK .originBgp [""] z → Q z) :
    ∀ p, N.routers[i].bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination N.routers[i].config p → ∀ pol,
      name.bind N.routers[i].config.routingPolicies.find? = some pol → ∀ x, Iface i x →
      InBlock block x → FitsOptP block Q (Bgp.redistribute N.routers[i].config p pol mech x) := by
  obtain ⟨-, -, -, hkf, -, -, -, -, -, -, -, hexp, -⟩ := rf hF i.isLt
  intro p hp name mech hnm pol hpol x hx hin
  rcases iface_cases hkf hx with ⟨he, hb, hg, hpr⟩ | ⟨hg, a, hb, _⟩
  · have hcfg : N.routers[i] = N.routers[e00]'hF.e00_lt := getElem_idx_eq he i.isLt
    have hE := hF.bgpE00
    rw [← hcfg, hp] at hE
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    unfold bgpOrigination at hnm
    rw [show N.routers[i].config.exportBgpFromBgpRib = true from hexp] at hnm
    simp only [ite_true, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hE.1] at hpol
      simp only [Option.bind_some] at hpol
      have ht := hF.origin p pol (by rw [← hcfg]; exact hpol) x (inBlock_iff.mp hin) hb hg hpr
      rw [← hcfg] at ht
      exact fitsOptP_of_triple (triple_weaken ht (hQ he))
    · rw [hE.2] at hpol
      simp at hpol
  · intro y hy
    rw [redistribute_bgp (by simp [Route.isBgpRoute, hb, hg])] at hy
    cases hy

theorem labelOf_block {u v : Nat} (hu : roleOf u = .a0) (hv : roleOf v = .e00) :
    (labelOf u v).mode = .block := by
  unfold labelOf; rw [hu, hv]

/-- **CB-root `sel` at `edge0_0`**: with its connected subnet in its main RIB, `edge0_0`
originates the destination and selects its own route. -/
theorem root_sel (hF : Facts N) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N ⟨e00, hF.e00_lt⟩ x) (hY : ∀ w, Inv N w (Y w))
    (hown : Q N ⟨e00, hF.e00_lt⟩ .conn (Y ⟨e00, hF.e00_lt⟩)) :
    Q N ⟨e00, hF.e00_lt⟩ .sel (N.system.update ⟨e00, hF.e00_lt⟩ Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hF.step ⟨e00, hF.e00_lt⟩ Y x (by rw [hx]; simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  simp only [Fin.getElem_fin] at hbgp
  obtain ⟨hidx, -, -, hkf, -, -, -, -, -, hann, hext, hexp, hbgpm, hlinks, -, he00⟩ :=
    rf hF hF.e00_lt
  rw [hidx] at hbgp
  cases hp : (N.routers[e00]'hF.e00_lt).bgp with
  | none => rw [hp] at hbgpm; cases hbgpm
  | some p =>
  rw [hp] at hbgpm
  simp only [Bool.and_eq_true] at hbgpm
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y e00).main) (N.states Y e00).bgp cands).2 := by
    rw [← hres]
  rw [states_eq hF.e00_lt] at hc hbest
  -- The connected subnet, and its origination.
  obtain ⟨c, hcm, hc1, hc2, hc3, hc4⟩ := hown.2 rfl
  have hE := hF.bgpE00
  rw [hp] at hE
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp hF.polE00
  have ht := hF.origin p pol hpol c hc1 hc2 hc3 hc4
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
  have hnm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      bgpOrigination (N.routers[e00]'hF.e00_lt).config p := by
    unfold bgpOrigination
    rw [hexp]
    simp
  obtain ⟨y, hy, hyn⟩ := originated_cand hc hnm (pol := pol) (by rw [hE.1]; exact hpol) hcm ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y ⟨e00, hF.e00_lt⟩).main) (old := (Y ⟨e00, hF.e00_lt⟩).bgp) hy
  have hbn' : b.network = FatTree.dst := by
    rw [hbn, hyn, redistribute_network ho, hc1]
  -- Every candidate for the destination is `edge0_0`'s own route.
  have hroleE : roleOf e00 = .e00 := by
    rcases kind_cases hkf with ⟨_, h, _⟩ | ⟨hne, _⟩
    · exact h
    · exact absurd rfl hne
  have horig := origination_fits hF ⟨e00, hF.e00_lt⟩ (Q := IfaceK .originBgp [""])
    (fun _ _ hz => hz) p hp
  have hfits := bgpCandidates_fits (block := block) (Q := IfaceK .originBgp [""])
    (Pold := Iface e00) (Pk := fun k => Iface k) (M := fun _ _ => False) hc hann hbgpm.1
    horig
    (by
      intro ip s hs
      simp only [Array.isEmpty_iff] at hext
      rw [hext] at hs
      simp at hs)
    (fun l hl k _ => (hlinks l hl).2.2.1) (fun l hl k _ => (hlinks l hl).2.2.2.1)
    (by
      intro l hl k hk x hx hin
      refine send_fits hF hF.e00_lt hl hk hx hin fun h => ?_
      exfalso
      rcases h with h | h
      · rw [labelOf_block ((he00 rfl).2 l hl) hroleE] at h; cases h
      · exact (hlinks l hl).2.1 h)
    (Every.ofKeepsP (hY ⟨e00, hF.e00_lt⟩)).1
    (by intro a ha; rw [hx] at ha; simp at ha)
    (fun l _ => (Every.ofKeepsP (keeps_states hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (keeps_states hY l.sender)).2.2.1)
  obtain ⟨_, a, hba, _, hrf, _⟩ :=
    hfits b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr hbn')
  refine ⟨b, hbest ▸ hb, hbn', ⟨a, hba⟩, Or.inr ?_⟩
  simp [hba, hrf]

/-- **CB-edge**: over a link that delivers, once the sender selects and advertises a route,
the receiver, whose main RIB resolves the sender's address, selects and advertises one. -/
theorem edge_sel (hF : Facts N) (u v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender = u.val) (hm : (labelOf u v).mode = .deliver)
    (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Quiet N v x)
    (hY : ∀ w, Inv N w (Y w)) (hsrc : Q N u .sel (Y u)) (hown : Q N v .conn (Y v)) :
    Q N v .sel (N.system.update v Y x) := by
  obtain ⟨r, hr, hrn, ⟨a, hra⟩, hkeep⟩ := hsrc
  obtain ⟨-, -, -, hkfu, -, -, -, -, -, -, -, hexpu, hbgpu, -, -, -⟩ := rf hF u.isLt
  obtain ⟨hidxv, -, -, hkfv, -, -, -, -, -, -, -, -, hbgpv, hlinksv, hbasev, -⟩ := rf hF v.isLt
  have hlv : l ∈ (N.routers[v.val]'v.isLt).bgpLinks := hl
  have hu : l.sender < N.size := (hlinksv l hlv).1
  have hiface : Iface l.sender r := hs ▸ (Every.ofKeepsP (hY u)).2.2.1 r hr (inBlock_iff.mpr hrn)
  have hkf' : kindFact l.sender = true := hs ▸ hkfu
  have hm' : (labelOf l.sender v).mode = .deliver := hs ▸ hm
  -- The link delivers the route.
  have ht := hF.vc v v.isLt l hlv hu r hrn (pre_of v hkf' hiface ⟨a, hra⟩)
  simp only [Post, Err, hm'] at ht
  obtain ⟨e, he, z, hz, hznh, -⟩ := through_of_triple ht
  -- The receiver's update.
  have hinv := inv_update hF v Y x hx hY
  obtain ⟨st, hst, hupd⟩ := update_ok N hF.step v Y x (by rw [hx]; simp)
  rw [hupd] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  simp only [Fin.getElem_fin] at hbgp
  rw [hidxv] at hbgp
  cases hp : (N.routers[v.val]'v.isLt).bgp with
  | none => rw [hp] at hbgpv; cases hbgpv
  | some p =>
  rw [hp] at hbgpv
  simp only [Bool.and_eq_true] at hbgpv
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y v.val).main) (N.states Y v.val).bgp cands).2 := by
    rw [← hres]
  -- What the sender sends.
  have hk : N.routers[l.sender]? = some (N.routers[l.sender]'hu) := Array.getElem?_eq_getElem hu
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hlv hk
  have hYu : N.states Y l.sender = Y u := by rw [states_eq hu]; congr 1; exact Fin.ext hs
  have hkr : N.routers[l.sender]'hu = N.routers[u.val]'u.isLt := getElem_idx_eq hs hu
  have hxs' := hxs
  rw [hYu, hkr] at hxs'
  rw [hkr] at he
  cases hpu : (N.routers[u.val]'u.isLt).bgp with
  | none => rw [hpu] at hbgpu; cases hbgpu
  | some pu =>
  have hap : l.session.reverse.additionalPaths = false := (hlinksv l hlv).2.2.1
  have hemem : e ∈ xs := by
    rcases hkeep with hact | hself
    · exact exports_mem hxs' hpu hap hr hact he
    · exact exports_mem_self hxs' hpu hap hexpu hr hself he
  -- The receiver gets a candidate for the destination.
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y v.val).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [states_eq v.isLt]
    exact hown.1 l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hlv _ hk xs hxs e hemem z hz hres'
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y v.val).main) (old := (N.states Y v.val).bgp) hy
  have hbn' : b.network = FatTree.dst := hbn.trans hyn
  have hbB : b ∈ st.bgpBest := hbest ▸ hb
  -- The receiver's interface: a routing BGP route.
  have hv00 : v.val ≠ e00 := by
    intro h
    rcases kind_cases hkfv with ⟨_, hro, _⟩ | ⟨hne, _⟩
    · exact (labelOf_deliver hm').2.2 hro
    · exact hne h
  have hbI : Iface v b := (Every.ofKeepsP hinv).2.2.1 b hbB (inBlock_iff.mpr hbn')
  have hbnr := iface_nonRouting hkfv hv00 hbI
  have hbb : ∃ a, b.bgp = some a := by
    rcases iface_cases hkfv hbI with ⟨h, _⟩ | ⟨_, a, ha, _⟩
    · exact absurd h hv00
    · exact ⟨a, ha⟩
  -- It is the only route for the destination the main RIB is offered, so it is active.
  have hbase : (N.routers[v].base.all fun y => outsideB block y.network) = true := by
    refine Array.all_eq_true'.mpr fun y hy => ?_
    rcases hbasev y hy with h | ⟨h, _⟩
    · exact h
    · exact absurd h hv00
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (brp hF v) hbase
    (by rw [show N.routers[v].index = v.val from hidxv]; exact keeps_states hY _)
    (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  simp only [Fin.getElem_fin] at hmain
  rw [hp] at hmain
  have hexpo : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed
    simp [hbgpv.2]
  dsimp only at hmain
  rw [hexpo] at hmain
  have hbmain : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
    apply mem_mainRib_of_only
    · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hbB, by simp [hbnr]⟩)
    · exact hbnr
    · intro y hy hyn hynr
      rcases Array.mem_append.mp hy with hy | hy
      · exact absurd (inBlock_iff.mpr (hyn.trans hbn')) (hoth y hy)
      · have hy' := (Array.mem_filter.mp hy).1
        rw [hbest] at hy'
        exact selectBgp_unique hy' hb hyn
  refine ⟨b, hbB, hbn', hbb, Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hbmain

/-! ## The CB-graph and the conclusion -/

/-- **The CB-graph** of a network that meets the facts. -/
def graph (hF : Facts N) : SystemCBGraph N.system (FatTree.Quiet N) Idx (show N.system.State from {})
    where
  Inv := Inv N
  Q := Q N
  roots := roots N
  edges := edges N
  edge_ne := by
    intro e he
    simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, l, -, hl⟩ := he
    split at hl
    · rename_i h
      cases hl
      intro heq
      exact h.2.1 (congrArg Fin.val heq)
    · cases hl
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := inv_update hF
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      hF.e00_lt, dite_true, List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact root_conn hF v Y x hx
    · exact root_sel hF Y x hx hY (hown .conn (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, l, hl, he⟩ := he
    split at he
    · rename_i h
      cases he
      exact edge_sel hF ⟨l.sender, h.1⟩ v (Array.mem_toList_iff.mp hl) rfl h.2.2 Y x hx hY hsrc
        (hown .conn (by simp))
    · cases he

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, -, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem pathTiers_eq {i : Fin N.size} {r : Route} {l : List Nat}
    (h : r.asPath.toList = l.map AsSet.single) : FatTree.pathTiers N i r = tiersOf N i l := by
  unfold FatTree.pathTiers tiersOf
  rw [h, ← List.map_reverse, List.mapM_map]
  rfl

/-- A route of router `i`'s interface is valley-free. -/
theorem vf_of_iface (hF : Facts N) (i : Fin N.size) {r : Route} (hI : Iface i r) :
    FatTree.ValleyFree N i r := by
  have hkf := (rf hF i.isLt).2.2.2.1
  have hs : ∃ s ∈ pathsOf i, r.asPath.render = s := by
    rcases iface_cases hkf hI with ⟨he, hb, -⟩ | ⟨-, a, hb, hm⟩
    · rcases kind_cases hkf with ⟨_, _, _, hp⟩ | ⟨hne, _⟩
      · exact ⟨"", by rw [hp]; simp, by simp [Route.asPath, hb, AsPath.render]⟩
      · exact absurd he hne
    · exact ⟨_, hm, by simp [Route.asPath, hb]⟩
  obtain ⟨s, hsm, hrs⟩ := hs
  have hv := List.all_eq_true.mp (hF.vf i i.isLt) s hsm
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨hsr, hck⟩ := hv
  have hpath := asPath_of_render (hrs.trans hsr)
  unfold vfCheck at hck
  split at hck
  · rename_i ts hts
    exact ⟨ts, (pathTiers_eq hpath).trans hts, upThenDown_of hck⟩
  · cases hck

/-- The requirement follows from the invariants and `sel` at every router. -/
theorem requirement (hF : Facts N) (Y : Fin N.size → RouterState) (hY : ∀ v, Inv N v (Y v))
    (hQ : ∀ v, Q N v .sel (Y v)) : FatTree.ValleyFree.Requirement N Y := by
  intro i
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hrn, -⟩ := hQ i
    exact ⟨r, hr, hrn⟩
  · rintro r ⟨hr, hrn⟩
    exact vf_of_iface hF i ((Every.ofKeepsP (hY i)).2.2.1 r hr (inBlock_iff.mpr hrn))

/-- **Valley-freeness is eventually stable**, by the CB-graph, for a network that meets the
facts. -/
theorem valley_free_of (hF : Facts N) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.ValleyFree.Requirement N) :=
  (graph hF).eventuallyStable (X := N.init) (fun _ => keepsBlockP_empty)
    ((List.finRange N.size).map fun v => (v, Idx.sel))
    (by
      intro f hf
      simp only [List.mem_map, List.mem_finRange, true_and] at hf
      obtain ⟨v, rfl⟩ := hf
      exact connected_of_mem_closure (hF.conn v))
    _ (fun Y hY hQ => requirement hF Y hY fun v => hQ (v, .sel) (by simp))

end FatTree.Irregular.K12.Trial
