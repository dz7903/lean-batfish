import LeanBatfishLib.Lemmas.Model.Blocks
import LeanBatfishLib.Lemmas.Routing.BgpRoutes

/-!
# Which routes a router can hold for a block, given by predicates

This is `LeanBatfishLib/Lemmas/Model/Blocks.lean` with predicates in place of finite lists of
routes. There, a router state keeps a block in `U : Array Route` (`KeepsBlock`) and
`step_block` proves that an update keeps it from a Boolean check over the arrays
(`Network.blockRouterCheck`), decided by `native_decide`. Here the routes a router may hold in
the block are those satisfying a predicate `P : Route → Prop` (`KeepsBlockP`), the routes
peers outside the network announce are given by a predicate `M` (a *menu*), and the checks
that mention the routes become `Prop` hypotheses quantified over routes, collected in the
structures `BgpBlockP` and `BlockRouterP` so that each field can be proved on its own (for
example by a solver on a symbolic route). Checks that do not mention the routes, such as "the
announcements are outside the block", stay Boolean.

`KeepsBlock block U x` is `KeepsBlockP block (· ∈ U) x` (`keepsBlock_iff`), and the Boolean
checks give the structures (`BlockRouterP.of_check`), so `step_block` is an instance of
`step_blockP`.

The OSPF and IS-IS parts reuse the lemmas of `Blocks.lean` unchanged: a router that keeps the
block in `P` keeps it in the finite list of its own routes (`keepsBlock_routes`), and the
redistribution checks, stated for every route of `P`, hold in particular on that list.
-/

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

/-! ## The invariant -/

/-- Route `r` is outside the block, or satisfies `P`. -/
def FitsP (block : Prefix → Bool) (P : Route → Prop) (r : Route) : Prop := InBlock block r → P r

/-- The router keeps the block in `P`: the routes of its main and BGP RIBs in the block satisfy
`P`, and its OSPF and IS-IS tables have none in the block. -/
def KeepsBlockP (block : Prefix → Bool) (P : Route → Prop) (x : RouterState) : Prop :=
  Every (FitsP block P) (x.main ++ x.bgp ++ x.bgpBest) ∧
  Every (fun y => ¬ InBlock block y)
    (x.ospfIntra ++ x.ospfInter ++ x.ospfE1 ++ x.ospfE2 ++ x.isisL1 ++ x.isisL2)

/-- Keeping the block in `U` is keeping it in the predicate "is one of `U`". -/
theorem keepsBlock_iff {block : Prefix → Bool} {U : Array Route} {x : RouterState} :
    KeepsBlock block U x ↔ KeepsBlockP block (· ∈ U) x := Iff.rfl

theorem keepsBlockP_empty {block : Prefix → Bool} {P : Route → Prop} :
    KeepsBlockP block P {} := by
  constructor <;> simp [Every]

/-- What `KeepsBlockP` gives about each table. -/
theorem Every.ofKeepsP {block : Prefix → Bool} {P : Route → Prop} {x : RouterState}
    (h : KeepsBlockP block P x) :
    Every (FitsP block P) x.main ∧ Every (FitsP block P) x.bgp ∧ Every (FitsP block P) x.bgpBest ∧
      Every (fun y => ¬ InBlock block y) x.ospfIntra ∧
      Every (fun y => ¬ InBlock block y) x.ospfInter ∧
      Every (fun y => ¬ InBlock block y) x.ospfE1 ∧
      Every (fun y => ¬ InBlock block y) x.ospfE2 ∧
      Every (fun y => ¬ InBlock block y) x.isisL1 ∧
      Every (fun y => ¬ InBlock block y) x.isisL2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [Every.append, and_assoc] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

/-- A router that keeps the block in `P` keeps it in the list of its own routes. -/
theorem keepsBlock_routes {block : Prefix → Bool} {P : Route → Prop} {x : RouterState}
    (h : KeepsBlockP block P x) : KeepsBlock block (x.main ++ x.bgp ++ x.bgpBest) x :=
  ⟨fun _ hy _ => hy, h.2⟩

/-- A route outside the block fits. -/
theorem fitsP_of_outside {block : Prefix → Bool} {P : Route → Prop} {r : Route}
    (h : ¬ InBlock block r) : FitsP block P r := fun hr => absurd hr h

/-- Routes outside the block fit. -/
theorem Every.fitsP {block : Prefix → Bool} {P : Route → Prop} {rs : Array Route}
    (h : Every (fun y => ¬ InBlock block y) rs) : Every (FitsP block P) rs :=
  fun y hy => fitsP_of_outside (h y hy)

/-! ## Conditions on single routes -/

/-- A step that may produce a route produces one that fits. -/
def FitsOptP (block : Prefix → Bool) (P : Route → Prop) (e : EvalM (Option Route)) : Prop :=
  ∀ y, e = .ok (some y) → FitsP block P y

/-- A step that may produce a route produces none. -/
def NoRouteP (e : EvalM (Option Route)) : Prop := ∀ y, e = .ok (some y) → False

theorem noRoute_of_noRouteP {e : EvalM (Option Route)} (h : NoRouteP e) : noRoute e = true := by
  match e, h with
  | .ok (some y), h => exact (h y rfl).elim
  | .ok none, _ => rfl
  | .error _, _ => rfl

/-- The Boolean check `inU` on the routes of `V`, when they fit `P` and every route of `P` in
the block passes the test. -/
theorem inU_of_forall {block : Prefix → Bool} {P : Route → Prop} {V : Array Route}
    {test : Route → Bool} (hV : Every (FitsP block P) V)
    (h : ∀ x, P x → InBlock block x → test x = true) : inU block V test = true := by
  simp only [inU, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true']
  intro x hx
  by_cases hin : block x.network = true
  · exact Or.inr (h x (hV x hx hin) hin)
  · exact Or.inl (by simpa using hin)

/-- A transformation that keeps networks maps a route that fits `P` to one that fits `Q`, when
it maps every route of `P` in the block to one that fits `Q`. -/
theorem fitsP_transform {block : Prefix → Bool} {P Q : Route → Prop}
    {f : Route → EvalM (Option Route)}
    (hnet : ∀ x y, f x = .ok (some y) → y.network = x.network)
    (hP : ∀ x, P x → InBlock block x → FitsOptP block Q (f x))
    {x y : Route} (hx : FitsP block P x) (hy : f x = .ok (some y)) : FitsP block Q y := by
  intro hyin
  have hxin : InBlock block x := by
    show block x.network = true; rw [← hnet x y hy]; exact hyin
  exact hP x (hx hxin) hxin y hy hyin

/-! ## OSPF and IS-IS -/

/-- Redistribution into OSPF of what the main RIB holds in the block gives nothing. -/
def OspfOwnP (block : Prefix → Bool) (P : Route → Prop) (r : Router) : Prop :=
  match r.ospf, r.ospfExport with
  | some p, some pol =>
    p.generatedRoutes.all (outsideB block ·.network) = true ∧
      ∀ x, P x → InBlock block x → NoRouteP (Ospf.redistribute r.config p pol x)
  | _, _ => True

/-- Redistribution into IS-IS of what the main RIB holds in the block gives nothing. -/
def IsisOwnP (block : Prefix → Bool) (P : Route → Prop) (r : Router) : Prop :=
  match r.isis, r.isisExport with
  | some p, some pol => ∀ x, P x → InBlock block x → NoRouteP (Isis.redistribute r.config p pol x)
  | _, _ => True

theorem ospfOwnB_of {block : Prefix → Bool} {P : Route → Prop} {V : Array Route} {r : Router}
    (hc : OspfOwnP block P r) (hV : Every (FitsP block P) V) : ospfOwnB block V r = true := by
  unfold OspfOwnP at hc
  unfold ospfOwnB
  split
  · rename_i p pol hp hpol
    simp only [hp, hpol] at hc
    simp only [Bool.and_eq_true]
    exact ⟨hc.1, inU_of_forall hV fun x hx hin => noRoute_of_noRouteP (hc.2 x hx hin)⟩
  · rfl

theorem isisOwnB_of {block : Prefix → Bool} {P : Route → Prop} {V : Array Route} {r : Router}
    (hc : IsisOwnP block P r) (hV : Every (FitsP block P) V) : isisOwnB block V r = true := by
  unfold IsisOwnP at hc
  unfold isisOwnB
  split
  · rename_i p pol hp hpol
    simp only [hp, hpol] at hc
    exact inU_of_forall hV fun x hx hin => noRoute_of_noRouteP (hc x hx hin)
  · rfl

/-! ## BGP -/

/-- What router `k` sends over session `s` (seen from `k`) of a route `x`, imported by a router
with configuration `c` over session `s'`, fits `P`. -/
def SendFitsP (block : Prefix → Bool) (P : Route → Prop) (k : Router) (s : Bgp.Session)
    (c : Configuration) (s' : Bgp.Session) (x : Route) : Prop :=
  (∀ y, Bgp.exportRoute k.config s x = .ok (some y) → FitsOptP block P (Bgp.importRoute c s' y)) ∧
  (x.isBgpRoute = false → ∀ y, Bgp.exportMainRibRoute k.config s x (fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some y) →
    FitsOptP block P (Bgp.importRoute c s' y))

/-- The conditions for BGP at router `r`, when router `i` keeps the block in `P i` and the
routes peers outside the network announce to router `i` from address `ip` in the block satisfy
`M i ip` (the analog of `bgpBlockB`). -/
structure BgpBlockP (N : Network) (block : Prefix → Bool) (P : Nat → Route → Prop)
    (M : Nat → Ip → Route → Prop) (r : Router) : Prop where
  /-- The announcements are outside the block. -/
  announcements : r.announcements.all (outsideB block ·.network) = true
  /-- The aggregates are outside the block. -/
  aggregates : ∀ p, r.bgp = some p → p.aggregates.all (outsideB block ·.network) = true
  /-- Redistributing a route of the main RIB in the block gives a route that fits. -/
  origination : ∀ p, r.bgp = some p → ∀ name mech, (name, mech) ∈ bgpOrigination r.config p →
    ∀ pol, name.bind r.config.routingPolicies.find? = some pol →
    ∀ x, P r.index x → InBlock block x → FitsOptP block (P r.index) (Bgp.redistribute r.config p pol mech x)
  /-- Importing what a peer outside the network announces in the block gives a route that
  fits. -/
  external : ∀ ip s, (ip, s) ∈ r.externalPeers → ∀ x, M r.index ip x → InBlock block x →
    FitsOptP block (P r.index) (Bgp.importRoute r.config s x)
  /-- Neighbors do not send additional paths. -/
  addPaths : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    l.session.reverse.additionalPaths = false
  /-- The routes neighbors generate for this router are outside the block. -/
  generated : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true
  /-- What a neighbor sends of its routes in the block, imported, fits. -/
  send : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    ∀ x, P l.sender x → InBlock block x →
    SendFitsP block (P r.index) k l.session.reverse r.config l.session x

/-- The routes router `k` sends over `s`, imported over `s'` by a router with configuration
`c`, fit `P`, when the routes of `k`'s main RIB and its best paths fit `Pk` and what it sends
of `Pk` fits. Without add-path a router sends nothing else of its tables, so `Pk` may say more
than what `k` keeps: for instance, which route `k` has selected. -/
theorem received_fitsP' {block : Prefix → Bool} {P Pk : Route → Prop} {k : Router}
    {ks : RouterState} {s : Bgp.Session} {c : Configuration} {s' : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hkmain : Every (FitsP block Pk) ks.main)
    (hbest : Every (FitsP block Pk) ks.bgpBest)
    (hadd : s.additionalPaths = false)
    (hgen : ∀ g ∈ s.localEnd.peer.generatedRoutes, outsideB block g.network = true)
    (hU : ∀ x, Pk x → InBlock block x → SendFitsP block P k s c s' x)
    {y z : Route} (hy : y ∈ ys) (hz : Bgp.importRoute c s' y = .ok (some z)) :
    FitsP block P z := by
  have hzy : z.network = y.network := (importRoute_network hz).1
  -- A route that gets imported fits if the route it was exported from fits.
  have hfrom : ∀ x, FitsP block Pk x → ∀ e : EvalM (Option Route),
      (e = Bgp.exportRoute k.config s x ∨ (x.isBgpRoute = false ∧ e = Bgp.exportMainRibRoute
        k.config s x fun g => (Array.find? (fun x => x.network == g.network)
          k.vrf.generatedRoutes).bind fun gr => gr.attributePolicy.bind k.config.routingPolicies.find?)) →
      e = .ok (some y) → y.network = x.network → FitsP block P z := by
    intro x hx e he hey hnet hzin
    have hxin : InBlock block x := by
      show block x.network = true; rw [← hnet, ← hzy]; exact hzin
    have ht := hU x (hx hxin) hxin
    rcases he with he | ⟨hb, he⟩
    · exact ht.1 y (by rw [← he]; exact hey) z hz hzin
    · exact ht.2 hb y (by rw [← he]; exact hey) z hz hzin
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      try simp only [] at hpairs
      split at hpairs
      case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
      case h_1 p' _ =>
        obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
        have hsplit : ∃ fromMain, pairs = fromRib ++ fromMain ∧ (fromMain = #[] ∨
            Router.collect ks.main.toList (fun r =>
              if r.isBgpRoute = true then pure #[]
              else do
                let o ← Bgp.exportMainRibRoute k.config s r fun g =>
                  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                    gr.attributePolicy.bind k.config.routingPolicies.find?
                pure (Option.map (fun x => (r, x)) o).toArray) = .ok fromMain) := by
          split at hpairs
          · simp [bind, Except.bind, pure, Except.pure] at hpairs
            exact ⟨#[], by simp [hpairs], Or.inl rfl⟩
          · obtain ⟨fromMain, hm, hpairs⟩ := bind_ok hpairs
            simp only [pure, Except.pure, Except.ok.injEq] at hpairs
            exact ⟨fromMain, hpairs.symm, Or.inr hm⟩
        obtain ⟨fromMain, rfl, hmain⟩ := hsplit
        rcases Array.mem_append.mp hq with hq | hq
        · obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib hq
          split at hws
          · obtain ⟨o, ho, hws⟩ := bind_ok hws
            simp only [pure, Except.pure, Except.ok.injEq] at hws
            subst hws
            cases o with
            | none => simp at hq
            | some r'' =>
              have hq' : r = x ∧ r' = r'' := by simpa using hq
              have ho' : Bgp.exportRoute k.config s x = .ok (some y) := by rw [hyr, hq'.2]; exact ho
              have hxfit : FitsP block Pk x := by
                have hx := Array.mem_toList_iff.mp hx
                split at hx
                · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
                · exact hbest x hx
              exact hfrom x hxfit _ (Or.inl rfl) ho' (exportRoute_network ho').1
          · simp [pure, Except.pure] at hws; subst hws; simp at hq
        · rcases hmain with rfl | hmain
          · simp at hq
          · obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hmain hq
            split at hws
            · simp [pure, Except.pure] at hws; subst hws; simp at hq
            · rename_i hb
              obtain ⟨o, ho, hws⟩ := bind_ok hws
              simp only [pure, Except.pure, Except.ok.injEq] at hws
              subst hws
              cases o with
              | none => simp at hq
              | some r'' =>
                have hq' : r = x ∧ r' = r'' := by simpa using hq
                have ho' := ho
                rw [← hq'.2, ← hyr] at ho'
                exact hfrom x (hkmain x (Array.mem_toList_iff.mp hx)) _
                  (Or.inr ⟨by simpa using hb, rfl⟩) ho' (exportMainRibRoute_network ho').1
    · obtain ⟨g, hg, zs, hzs, hy⟩ := mem_collect hgens hy
      obtain ⟨ogr, hgr, hzs⟩ := bind_ok hzs
      cases ogr with
      | none => simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      | some gr =>
        simp only [] at hzs
        obtain ⟨b, hb, hzs⟩ := bind_ok hzs
        obtain ⟨o, ho, hzs⟩ := bind_ok hzs
        simp only [pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs
        cases o with
        | none => simp at hy
        | some y' =>
          simp at hy; subst hy
          refine fitsP_of_outside ?_
          show ¬ block z.network = true
          rw [hzy, (exportRoute_network ho).1, fromGenerated_network hb, activate_network hgr]
          exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hg))

/-- The routes router `k` sends over `s`, imported over `s'` by a router with configuration
`c`, fit `P`, when `k` keeps the block in `Pk` and what it sends of `Pk` fits. -/
theorem received_fitsP {block : Prefix → Bool} {P Pk : Route → Prop} {k : Router}
    {ks : RouterState} {s : Bgp.Session} {c : Configuration} {s' : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hk : KeepsBlockP block Pk ks)
    (hadd : s.additionalPaths = false)
    (hgen : ∀ g ∈ s.localEnd.peer.generatedRoutes, outsideB block g.network = true)
    (hU : ∀ x, Pk x → InBlock block x → SendFitsP block P k s c s' x)
    {y z : Route} (hy : y ∈ ys) (hz : Bgp.importRoute c s' y = .ok (some z)) :
    FitsP block P z :=
  received_fitsP' h (Every.ofKeepsP hk).1 (Every.ofKeepsP hk).2.2.1 hadd hgen hU hy hz

/-- What a router sends fits a weaker predicate. -/
theorem SendFitsP.mono {block : Prefix → Bool} {P P' : Route → Prop} {k : Router}
    {s : Bgp.Session} {c : Configuration} {s' : Bgp.Session} {x : Route}
    (h : SendFitsP block P k s c s' x) (hP : ∀ z, P z → P' z) : SendFitsP block P' k s c s' x :=
  ⟨fun y hy z hz hin => hP z (h.1 y hy z hz hin),
    fun hb y hy z hz hin => hP z (h.2 hb y hy z hz hin)⟩

/-- **The candidates of a BGP RIB fit `Q`**, stated with a predicate of its own for each
source: the router's old main RIB fits `Pold` and redistribution maps `Pold` into `Q`; what
peers outside the network announce is on the menu `M`, and its import fits `Q`; each
neighbor's main RIB and best paths fit `Pk` of the neighbor, and what it sends of them fits
`Q`. `bgpCandidates_blockP` is the case of one predicate per router. With other choices `Q` can
say where a candidate came from, or `Pk` which route a neighbor has selected. -/
theorem bgpCandidates_fits {block : Prefix → Bool} {Q Pold : Route → Prop}
    {Pk : Nat → Route → Prop} {M : Ip → Route → Prop}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {p : BgpProcess} {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    (hann : r.announcements.all (outsideB block ·.network) = true)
    (hagg : p.aggregates.all (outsideB block ·.network) = true)
    (horigin : ∀ name mech, (name, mech) ∈ bgpOrigination r.config p →
      ∀ pol, name.bind r.config.routingPolicies.find? = some pol →
      ∀ x, Pold x → InBlock block x → FitsOptP block Q (Bgp.redistribute r.config p pol mech x))
    (hext : ∀ ip s, (ip, s) ∈ r.externalPeers → ∀ x, M ip x → InBlock block x →
      FitsOptP block Q (Bgp.importRoute r.config s x))
    (haddp : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      l.session.reverse.additionalPaths = false)
    (hgens : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true)
    (hsend : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      ∀ x, Pk l.sender x → InBlock block x →
      SendFitsP block Q k l.session.reverse r.config l.session x)
    (hold : Every (FitsP block Pold) old.main)
    (hinput : ∀ a ∈ input, InBlock block a.2 → M a.1 a.2)
    (hmain : ∀ l ∈ r.bgpLinks, Every (FitsP block (Pk l.sender)) (X l.sender).main)
    (hbest : ∀ l ∈ r.bgpLinks, Every (FitsP block (Pk l.sender)) (X l.sender).bgpBest) :
    Every (FitsP block Q) cands := by
  simp only [Array.all_eq_true'] at hann hagg
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have horig' : Every (FitsP block Q) originated := by
    intro y hy
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hy
    have hc := horigin name mech (by simpa [bgpOrigination] using hnm)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact fitsP_transform (fun _ _ h => redistribute_network h) (hc pol hpol)
        (hold x (Array.mem_toList_iff.mp hx)) (mem_ret_toArray hws hy)
  have hannd' : Every (FitsP block Q) announced := by
    intro y hy
    obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
    refine fitsP_of_outside ?_
    show ¬ block y.network = true
    rw [announcementRoute_network (mem_ret_toArray hzs hy)]
    exact outside_of_outsideB (hann a (Array.mem_toList_iff.mp ha))
  have hrecv' : Every (FitsP block Q) received := by
    intro y hy
    obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
    have hl := Array.mem_toList_iff.mp hl
    split at hzs
    · rename_i k hk
      have hgen := hgens l hl k hk
      simp only [Array.all_eq_true'] at hgen
      obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact received_fitsP' hxs (hmain l hl) (hbest l hl) (haddp l hl k hk) hgen
        (hsend l hl k hk) (Array.mem_toList_iff.mp hx) (mem_ret_toArray hws hy)
    · simp [throw, throwThe, MonadExceptOf.throw] at hzs
  have hextl' : Every (FitsP block Q) external := by
    intro y hy
    obtain ⟨⟨ip, x⟩, he, zs, hzs, hy⟩ := mem_collect hextl hy
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i ip' s he'
      have hmem := Array.mem_of_find?_eq_some he'
      have hip : ip' = ip := by simpa using Array.find?_some he'
      have himp := mem_ret_toArray hzs hy
      intro hyin
      have hxin : InBlock block x := by
        show block x.network = true; rw [← (importRoute_network himp).1]; exact hyin
      have hxm := hinput (ip, x) (Array.mem_toList_iff.mp he) hxin
      exact hext ip' s hmem x (by rw [hip]; exact hxm) hxin y himp hyin
  have haggs' : Every (FitsP block Q) aggs := by
    intro y hy
    obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network haggs y hy
    refine fitsP_of_outside ?_
    show ¬ block y.network = true
    rw [hnet]; exact outside_of_outsideB (hagg a ha)
  intro y hy
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · exact horig' y (mem_localBest hy)
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hannd' y hy
    · exact hrecv' y hy
    · exact hextl' y hy
  · exact haggs' y hy


theorem bgpCandidates_blockP {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {p : BgpProcess} (hp : r.bgp = some p) {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    (hc : BgpBlockP N block P M r) (hold : KeepsBlockP block (P r.index) old)
    (hinput : ∀ a ∈ input, InBlock block a.2 → M r.index a.1 a.2)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlockP block (P l.sender) (X l.sender)) :
    Every (FitsP block (P r.index)) cands :=
  bgpCandidates_fits (Pold := P r.index) (Pk := P) (M := M r.index) h hc.announcements
    (hc.aggregates p hp) (hc.origination p hp) hc.external hc.addPaths hc.generated hc.send
    (Every.ofKeepsP hold).1 hinput (fun l hl => (Every.ofKeepsP (hlinks l hl)).1)
    (fun l hl => (Every.ofKeepsP (hlinks l hl)).2.2.1)

theorem bgpStep_blockP {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {res : Array Route × Array Route}
    (h : r.bgpStep N.routers X old oldMain input = .ok res)
    (hc : BgpBlockP N block P M r) (hold : KeepsBlockP block (P r.index) old)
    (hinput : ∀ a ∈ input, InBlock block a.2 → M r.index a.1 a.2)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlockP block (P l.sender) (X l.sender)) :
    Every (FitsP block (P r.index)) res.1 ∧ Every (FitsP block (P r.index)) res.2 := by
  cases hp : r.bgp with
  | none =>
    unfold Router.bgpStep at h
    simp [hp, pure, Except.pure] at h; subst h; simp
  | some p =>
    obtain ⟨cands, hc', rfl⟩ := Router.bgpStep_cands hp h
    have hcands := bgpCandidates_blockP hp hc' hc hold hinput hlinks
    exact ⟨fun y hy => hcands y (mem_selectBgp (Or.inl hy)),
      fun y hy => hcands y (mem_selectBgp (Or.inr hy))⟩

/-! ## A router's update -/

/-- The conditions on router `r` (the analog of `Network.blockRouterCheck`). -/
structure BlockRouterP (N : Network) (block : Prefix → Bool) (P : Nat → Route → Prop)
    (M : Nat → Ip → Route → Prop) (r : Router) : Prop where
  /-- The base routes (connected, local, static without conditions) fit. -/
  base : ∀ y ∈ r.base, FitsP block (P r.index) y
  /-- The conditional static routes are outside the block. -/
  statics : r.conditionalStatics.all (outsideB block ·.network) = true
  /-- The generated routes are outside the block. -/
  generated : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  /-- The local OSPF routes are outside the block. -/
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  /-- The local IS-IS routes of level 1 are outside the block. -/
  isisLocal1 : r.isisLocal1.all (outsideB block ·.network) = true
  /-- The local IS-IS routes of level 2 are outside the block. -/
  isisLocal2 : r.isisLocal2.all (outsideB block ·.network) = true
  /-- Redistribution into OSPF gives nothing in the block. -/
  ospfOwn : OspfOwnP block (P r.index) r
  /-- Redistribution into IS-IS gives nothing in the block. -/
  isisOwn : IsisOwnP block (P r.index) r
  /-- The conditions for BGP. -/
  bgp : BgpBlockP N block P M r

/-- **One update keeps the block**: router `r`'s update keeps the block in `P r.index`, when
`r` meets the conditions, its old state and its neighbors' states keep the block in their
predicates, and the routes peers outside the network announce in the block are on the menu. -/
theorem step_blockP {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop}
    {N : Network} {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step N.routers X input = .ok st) (hc : BlockRouterP N block P M r)
    (hold : KeepsBlockP block (P r.index) (X r.index))
    (hinput : ∀ a ∈ input, InBlock block a.2 → M r.index a.1 a.2)
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlockP block (P l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlockP block (P l.sender) (X l.sender))
    (hbgp : ∀ l ∈ r.bgpLinks, KeepsBlockP block (P l.sender) (X l.sender)) :
    KeepsBlockP block (P r.index) st := by
  have hstat := hc.statics
  have hgen := hc.generated
  unfold Router.step at h
  obtain ⟨⟨oi, oe, e1, e2, om⟩, hospfStep, h⟩ := bind_ok h
  have ho := ospfStep_block hospfStep (every_outside_of_all hc.ospfLocal)
    (ospfOwnB_of hc.ospfOwn hold.1) (keepsBlock_routes hold)
    (fun l hl => ⟨_, keepsBlock_routes (hospf l hl)⟩)
  simp only [] at h
  obtain ⟨⟨i1, i2, im⟩, hisisStep, h⟩ := bind_ok h
  have hi := isisStep_block hisisStep (every_outside_of_all hc.isisLocal1)
    (every_outside_of_all hc.isisLocal2) (isisOwnB_of hc.isisOwn hold.1) (keepsBlock_routes hold)
    (fun l hl => ⟨_, keepsBlock_routes (hisis l hl)⟩)
  simp only [] at h
  obtain ⟨⟨kept, best⟩, hbgpStep, h⟩ := bind_ok h
  have hb := bgpStep_blockP hbgpStep hc.bgp hold hinput hbgp
  simp only [] at h
  obtain ⟨stat, hstat', h⟩ := bind_ok h
  obtain ⟨gens, hgens, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- Static routes and generated routes are outside the block.
  have hstat'' : Every (fun y => ¬ InBlock block y) stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat' hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact every_outside_of_all hstat y (Array.mem_toList_iff.mp hx)
  have hgens' : Every (fun y => ¬ InBlock block y) gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      show ¬ block y.network = true
      rw [activate_network (mem_ret_toArray hzs hy)]
      simp only [Array.all_eq_true'] at hgen
      exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hgm))
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  obtain ⟨h6, h7⟩ := hb
  obtain ⟨h8, h9, h10⟩ := hi
  have hbase' : Every (FitsP block (P r.index)) r.base := hc.base
  have hexp : Every (FitsP block (P r.index)) (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) kept best
      | none => #[]) := by
    split
    · exact Every.exposed h6 h7
    · simp
  refine ⟨?_, ?_⟩
  · simp only [Every.append]
    refine ⟨⟨Every.mainRib ?_, h6⟩, h7⟩
    simp only [Every.append]
    exact ⟨⟨⟨⟨⟨hbase', hstat''.fitsP⟩, hgens'.fitsP⟩, h5.fitsP⟩, h10.fitsP⟩, Every.filter hexp⟩
  · show Every _ (_ ++ _ ++ _ ++ _ ++ _ ++ _)
    every

/-- With the conditions, the only routes in the block a router offers its main RIB are those
its BGP RIB exposes, when its base routes are outside the block. -/
theorem step_main_blockP {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : BlockRouterP N block P M r)
    (hbase : r.base.all (outsideB block ·.network) = true)
    (hold : KeepsBlockP block (P r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlockP block (P l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlockP block (P l.sender) (X l.sender)) :
    ∃ others, Every (fun y => ¬ InBlock block y) others ∧
      st.main = mainRib (others ++ (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) := by
  have hstat := hc.statics
  have hgen := hc.generated
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, _, hstat', hgens, _, _, hmain⟩ :=
    step_parts h
  have ho := ospfStep_block hospfStep (every_outside_of_all hc.ospfLocal)
    (ospfOwnB_of hc.ospfOwn hold.1) (keepsBlock_routes hold)
    (fun l hl => ⟨_, keepsBlock_routes (hospf l hl)⟩)
  have hi := isisStep_block hisisStep (every_outside_of_all hc.isisLocal1)
    (every_outside_of_all hc.isisLocal2) (isisOwnB_of hc.isisOwn hold.1) (keepsBlock_routes hold)
    (fun l hl => ⟨_, keepsBlock_routes (hisis l hl)⟩)
  have hstat'' : Every (fun y => ¬ InBlock block y) stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat' hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact every_outside_of_all hstat y (Array.mem_toList_iff.mp hx)
  have hgens' : Every (fun y => ¬ InBlock block y) gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      show ¬ block y.network = true
      rw [activate_network (mem_ret_toArray hzs hy)]
      simp only [Array.all_eq_true'] at hgen
      exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hgm))
  refine ⟨_, ?_, hmain⟩
  have := every_outside_of_all hbase
  have := ho.2.2.2.2
  have := hi.2.2
  every

/-! ## The Boolean checks are an instance -/

/-- The Boolean BGP checks give the conditions for the predicates "is one of `U i`" and "is
on `menu i ip`". -/
theorem BgpBlockP.of_check {N : Network} {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {r : Router} (hc : bgpBlockB N block U menu r = true) :
    BgpBlockP N block (fun i y => y ∈ U i) (fun i ip y => y ∈ menu i ip) r := by
  simp only [bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hc
  obtain ⟨⟨⟨hann, hbgp⟩, hext⟩, hlk⟩ := hc
  refine ⟨Array.all_eq_true'.mpr hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hp] at hbgp
    simp only [Bool.and_eq_true] at hbgp
    exact hbgp.1
  · intro p hp name mech hnm pol hpol x hx hxin y hy
    rw [hp] at hbgp
    simp only [Bool.and_eq_true] at hbgp
    have hc := List.all_eq_true.mp hbgp.2 (name, mech) hnm
    simp only [hpol] at hc
    exact fits_of_fitsOpt (of_inU hc hx hxin) hy
  · intro ip s hs x hx _ y hy
    exact fits_of_fitsOpt (hext (ip, s) hs x hx) hy
  · intro l hl k hk
    have hc := hlk l hl
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.1.1
  · intro l hl k hk
    have hc := hlk l hl
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.1.2
  · intro l hl k hk x hx hxin
    have hc := hlk l hl
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true'] at hc
    have ht := of_inU hc.2 hx hxin
    simp only [sendFitsB, Bool.and_eq_true, Bool.or_eq_true] at ht
    refine ⟨fun y hy z hz => ?_, fun hb y hy z hz => ?_⟩
    · rw [hy] at ht
      exact fits_of_fitsOpt (by simpa using ht.1) hz
    · rcases ht.2 with hb' | ht2
      · rw [hb] at hb'; cases hb'
      · rw [hy] at ht2
        exact fits_of_fitsOpt (by simpa using ht2) hz

/-- The Boolean checks on a router give the conditions for the predicates "is one of `U i`"
and "is on `menu i ip`"; with `keepsBlock_iff`, `step_block` follows from `step_blockP`. -/
theorem BlockRouterP.of_check {N : Network} {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {r : Router}
    (hc : N.blockRouterCheck block U menu r = true) :
    BlockRouterP N block (fun i y => y ∈ U i) (fun i ip y => y ∈ menu i ip) r := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbase, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospfc⟩, hisisc⟩, hbgpc⟩ := hc
  refine ⟨fun y hy => fits_of_fitsB (Array.all_eq_true'.mp hbase y hy), hstat, hgen, hol, hi1,
    hi2, ?_, ?_, BgpBlockP.of_check hbgpc⟩
  · unfold ospfOwnB at hospfc
    unfold OspfOwnP
    split
    · rename_i p pol hp hpol
      simp only [hp, hpol, Bool.and_eq_true] at hospfc
      refine ⟨hospfc.1, fun x hx hxin y hy => ?_⟩
      exact noRoute_ok (of_inU hospfc.2 hx hxin) hy
    · trivial
  · unfold isisOwnB at hisisc
    unfold IsisOwnP
    split
    · rename_i p pol hp hpol
      simp only [hp, hpol] at hisisc
      exact fun x hx hxin y hy => noRoute_ok (of_inU hisisc hx hxin) hy
    · trivial

/-- `step_block`, recovered from `step_blockP`. -/
example {block : Prefix → Bool} {U : Nat → Array Route} {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step N.routers X input = .ok st) (hc : N.blockRouterCheck block U menu r = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hinput : ∀ a ∈ input, InBlock block a.2 → a.2 ∈ menu r.index a.1)
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hbgp : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    KeepsBlock block (U r.index) st :=
  step_blockP h (BlockRouterP.of_check hc) hold hinput hospf hisis hbgp

end LeanBatfish.Model
