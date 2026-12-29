import experiments.fattree.runs.trial.Main

/-!
# Liveness of one update, from the transfer of routes over sessions

The predicates of the proof, and the plumbing that turns facts about single route transfers
(`importRoute` and `exportRoute` on one route, `LinkOpen` and `WanOpen`) into facts about a
router's update: a router that receives a route for `p` over an open session, or from the WAN,
ends up with an active best route for `p` (`HasRoute`).
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model Company

/-- What every route for `p` must be: external, of class `t`, for service `s`, a routing route,
without `NO_EXPORT` or `NO_ADVERTISE`, learned over eBGP. -/
def Good (t s : Nat) (r : Route) : Prop :=
  (communitiesOf r).contains externalTag = true ∧ OfClass t r ∧ OfService s r ∧
  r.nonRouting = false ∧ (communitiesOf r).contains Bgp.noExport = false ∧
  (communitiesOf r).contains Bgp.noAdvertise = false ∧ r.protocol = .bgp ∧
  r.isBgpRoute = true

/-- The tier of router `i`: 0 for branch routers up to 3 for gateways. -/
def tierOf (i : Fin network.size) : Nat := (tier (hostOf network i)).getD 0

/-- The ASes router `k` uses on its sessions. -/
def asesOf (k : Fin network.size) : List Nat :=
  network.routers[k].bgpLinks.toList.map (·.session.localAs)

/-- The ASes of the routers in higher tiers than router `i`. -/
def upAses (i : Fin network.size) : List Nat :=
  (List.finRange network.size).flatMap fun k => if tierOf i < tierOf k then asesOf k else []

/-- What a route for `p` held by router `i` must be: good; with an AS path made of ASes of
routers above `i` followed by an announcement's path (64500, then ASes below 4200000000); and,
below the gateways, marked as gone down (`65000:1`). -/
def GoodAt (t s : Nat) (i : Fin network.size) (r : Route) : Prop :=
  Good t s r ∧
  (∃ pre asns : List Nat, (∀ a ∈ pre, a ∈ upAses i) ∧ (∀ a ∈ asns, a < 4200000000) ∧
    r.asPath = ((pre ++ 64500 :: asns).map AsSet.single).toArray) ∧
  (IsGateway network i ∨ (communitiesOf r).contains downTag = true)

/-- The invariant of router `i`: its routes are usable for forwarding, and its routes for `p`
are good. -/
def Inv (p : Prefix) (t s : Nat) (i : Fin network.size) (x : RouterState) : Prop :=
  AllFwd x ∧ ∀ r, (r ∈ x.bgp ∨ r ∈ x.bgpBest ∨ r ∈ x.main) → r.network = p → GoodAt t s i r

/-- The router holds a best route for `p` that is active in its main RIB (so it exports it). -/
def HasRoute (p : Prefix) (x : RouterState) : Prop :=
  ∃ r, Selects x p r ∧ (Rib.ofRoutes x.main).isActive r = true

/-- The session `l` of router `i` (from `l.sender`) passes every route for `p` the sender may hold: the sender
exports it, `i` imports the export, and the result is a route for `p` whose next hop is the
sender's address on the session. -/
def LinkOpen (p : Prefix) (t s : Nat) (i : Fin network.size) (l : BgpLink) : Prop :=
  ∀ k : Fin network.size, l.sender = k.val → ∀ r, GoodAt t s k r → r.network = p →
    ∃ e z, Bgp.exportRoute network.routers[k].config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute network.routers[i].config l.session e = .ok (some z) ∧
      z.network = p ∧ z.nextHop = .ip l.session.remoteIp

/-- Gateway `g` imports every announcement of `p` its WAN peers may make. -/
def WanOpen (p : Prefix) (t s : Nat) (g : Fin network.size) : Prop :=
  ∀ e ∈ network.routers[g].externalPeers, ∀ a : Ip × Route, a.1 = e.1 → a.2.network = p →
    (∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin) → InOrder t s a.2 →
    ∃ z, Bgp.importRoute network.routers[g].config e.2 a.2 = .ok (some z) ∧ z.network = p ∧
      z.nextHop = .ip e.1

/-! ## The shape of the routers -/

/-- No conditional statics, generated routes, OSPF or IS-IS; BGP without multipath; base routes
in the network's own blocks; sessions without add-path; and the router's index is its
position. -/
def shapeB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone &&
    r.isis.isNone &&
    (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
    r.base.all (fun c => ownBlocks.any (·.containsPrefix c.network)) &&
    r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths && decide (l.sender < network.size)) &&
    r.index == i.val

def shapeCheck : Bool := (List.finRange network.size).all shapeB

theorem shapeCheck_ok : shapeCheck = true := by native_decide

structure Shape (i : Fin network.size) : Prop where
  statics : network.routers[i].conditionalStatics = #[]
  gens : network.routers[i].vrf.generatedRoutes.isEmpty = true
  ospf : network.routers[i].ospf = none
  isis : network.routers[i].isis = none
  bgp : ∃ p, network.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false
  base : ∀ c ∈ network.routers[i].base, ∃ q ∈ ownBlocks, q.containsPrefix c.network = true
  links : ∀ l ∈ network.routers[i].bgpLinks,
    l.session.reverse.additionalPaths = false ∧ l.sender < network.size
  index : network.routers[i].index = i.val

theorem shape (i : Fin network.size) : Shape i := by
  have h : shapeB i = true := by
    have := shapeCheck_ok
    simp only [shapeCheck, List.all_eq_true] at this
    exact this i (List.mem_finRange i)
  simp only [shapeB, Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', List.any_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hg⟩, ho⟩, hi⟩, hb⟩, hbase⟩, hl⟩, hidx⟩ := h
  refine ⟨hs, by simpa using hg, ho, hi, ?_, hbase, hl, hidx⟩
  revert hb
  cases network.routers[i].bgp with
  | none => simp
  | some p => intro hb; exact ⟨p, rfl, by simpa using hb⟩

/-! ## The main RIB holds only BGP routes for an external prefix -/

theorem step_main {i : Fin network.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers X x = .ok st) :
    st.main = mainRib (network.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have sh := shape i
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  simp only [Router.ospfStep, sh.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  simp only [Router.isisStep, sh.isis, pure, Except.pure, Except.ok.injEq] at hisis
  simp only [Router.activeStatics, sh.statics, List.toList_toArray, Array.toList_empty,
    Router.collect, pure, Except.pure, Except.ok.injEq] at hstat
  simp only [Router.generated, sh.gens, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgens
  obtain ⟨p0, hp0, hmp⟩ := sh.bgp
  rw [hmain, ← hospf, ← hisis, ← hstat, ← hgens, hp0]
  simp [exposed, hmp]

theorem main_bgp {p : Prefix} (hp : External p) {i : Fin network.size} {X : Nat → RouterState}
    {x : Input} {st : RouterState} (hst : network.routers[i].step network.routers X x = .ok st)
    {y : Route} (hy : y ∈ st.main) (hyp : y.network = p) : y ∈ st.bgpBest := by
  rw [step_main hst] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with hb | hb
  · obtain ⟨q, hq, hc⟩ := (shape i).base y hb
    rw [hyp, hp q hq] at hc
    cases hc
  · exact (Array.mem_filter.mp hb).1

theorem hasRoute_of_best {p : Prefix} (hp : External p) {i : Fin network.size}
    {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers X x = .ok st) {b : Route}
    (hb : b ∈ st.bgpBest) (hbn : b.network = p) (hnr : b.nonRouting = false) : HasRoute p st := by
  have hm := step_main hst
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := network.routers[i].base ++
    st.bgpBest.filter (!·.nonRouting)) (p := p)
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩), hbn, hnr⟩
  rw [← hm] at hy
  refine ⟨y, ⟨main_bgp hp hst hy hyn, hyn⟩, ?_⟩
  rw [hm] at hy ⊢
  exact isActive_mainRib hy

/-! ## Receiving a route -/

/-- The candidates of an update, and its BGP RIB. -/
theorem step_cands {i : Fin network.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers X x = .ok st) :
    ∃ p0 cands, network.routers[i].bgp = some p0 ∧
      network.routers[i].bgpCandidates network.routers p0 X (X network.routers[i].index)
        (Rib.ofRoutes (X network.routers[i].index).main) x = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (X network.routers[i].index).main)
        (X network.routers[i].index).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p0, hp0, _⟩ := (shape i).bgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp0 hbgp
  exact ⟨p0, cands, hp0, hc, by rw [← hres]⟩

theorem states_eq (Y : Fin network.size → RouterState) (k : Fin network.size) :
    network.states Y k.val = Y k := by
  simp [Network.states]

/-- A router that receives a good route for `p` over an open session ends up with a best route
for `p` (which is good when the update keeps the invariant). -/
theorem best_of_link {p : Prefix} {t s : Nat} {i k : Fin network.size}
    {Y : Fin network.size → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) x = .ok st)
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) (hlk : l.sender = k.val)
    (hopen : LinkOpen p t s i l) (hm : MainOk i (Y i))
    {r : Route} (hr : r ∈ (Y k).bgpBest) (hrp : r.network = p)
    (hact : (Rib.ofRoutes (Y k).main).isActive r = true) (hg : GoodAt t s k r) :
    ∃ b ∈ st.bgpBest, b.network = p := by
  obtain ⟨p0, cands, _, hc, hbest⟩ := step_cands hst
  have sh := shape i
  have hk : network.routers[l.sender]? = some network.routers[k] := by
    simp [hlk]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨e, z, he, hz, hzp, hzn⟩ := hopen k hlk r hg hrp
  obtain ⟨pk, hpk, _⟩ := (shape k).bgp
  rw [hlk, states_eq] at hxs
  have hex := exports_mem hxs hpk (sh.links l hl).1 hr hact he
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z = true := by
    rw [sh.index, states_eq]
    simp only [resolvedIn, hzn, Bool.or_eq_true]
    exact Or.inr (hm.1 l hl)
  obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hlk, states_eq]; exact hxs)
    e hex z hz hres
  have hyn : y.network = z.network := congrArg Prod.fst hys
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hy
  exact ⟨b, hbest ▸ hb, by rw [hbn, hyn, hzp]⟩

/-- A gateway that receives an announcement of `p` from its WAN peer ends up with a best route
for `p`. -/
theorem best_of_wan {p : Prefix} {t s : Nat} {g : Fin network.size}
    {Y : Fin network.size → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[g].step network.routers (network.states Y) x = .ok st)
    (hx : Announced network p t s g x) (hgw : IsGateway network g) (hopen : WanOpen p t s g)
    (hm : MainOk g (Y g)) : ∃ b ∈ st.bgpBest, b.network = p := by
  obtain ⟨p0, cands, _, hc, hbest⟩ := step_cands hst
  obtain ⟨a, ha, hap, e0, he0, hea⟩ := hx.2.2 hgw
  obtain ⟨e, hfind⟩ : ∃ e, network.routers[g].externalPeers.find? (·.1 == a.1) = some e := by
    cases h : network.routers[g].externalPeers.find? (·.1 == a.1) with
    | some e => exact ⟨e, rfl⟩
    | none =>
      have := Array.find?_eq_none.mp h e0 he0
      simp [hea] at this
  have hemem := Array.mem_of_find?_eq_some hfind
  have hee : e.1 = a.1 := by
    have := Array.find?_some hfind
    simpa using this
  obtain ⟨z, hz, hzp, hzn⟩ := hopen e hemem a hee.symm hap (hx.1 a ha) (hx.2.1 a ha hap)
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[g].index).main) z = true := by
    rw [(shape g).index, states_eq]
    simp only [resolvedIn, hzn, Bool.or_eq_true]
    exact Or.inr (hm.2 e hemem)
  obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).1 a ha e hfind z hz hres
  have hyn : y.network = z.network := congrArg Prod.fst hys
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (network.states Y network.routers[g].index).main)
    (old := (network.states Y network.routers[g].index).bgp) hy
  exact ⟨b, hbest ▸ hb, by rw [hbn, hyn, hzp]⟩

end Company.Policies.K4.Trial
