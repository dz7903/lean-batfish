import LeanBatfishLib.Lemmas.Model.Confinement

/-!
# Which routes a router can hold for a block of networks

A *block* is a set of networks, given by a test on prefixes, and `U` a finite list of routes. A router state keeps
the block in `U` (`KeepsBlock`) when every route of its main RIB and BGP RIB whose network is
in the block is one of `U`, and its OSPF and IS-IS tables hold no route in the block.

`step_block` proves that an update keeps the block in `U` when the router passes a check
computed on it (`Network.blockRouterCheck`) and what peers outside the network announce in the
block is among given lists (*menus*): routes the router originates are outside the block or
among `U`; routes of `U`, sent over a session, imported, or redistributed, give routes of `U`
(or none); and the menus, imported, give routes of `U`. Routes outside the block never enter
it, since no step changes a route's network. (`LeanBatfishLib.Methods.BlockSets` turns this
into an invariant of every run, and computes the sets.)

`exports_inBlock` then says where the routes a router sends in the block come from: the
export of a route of `U`. With both, what a router may send in the block is computable.
-/

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

/-- Route `r` is for a network in the block. -/
abbrev InBlock (block : Prefix → Bool) (r : Route) : Prop := block r.network = true

/-- Route `r` is outside the block, or one of `U`. -/
def Fits (block : Prefix → Bool) (U : Array Route) (r : Route) : Prop := InBlock block r → r ∈ U

/-- Every route of `rs` satisfies `P`. -/
def Every (P : Route → Prop) (rs : Array Route) : Prop := ∀ y ∈ rs, P y

/-- The router keeps the block in `U`: the routes of its main and BGP RIBs in the block are
among `U`, and its OSPF and IS-IS tables have none in the block. -/
def KeepsBlock (block : Prefix → Bool) (U : Array Route) (x : RouterState) : Prop :=
  Every (Fits block U) (x.main ++ x.bgp ++ x.bgpBest) ∧
  Every (fun y => ¬ InBlock block y)
    (x.ospfIntra ++ x.ospfInter ++ x.ospfE1 ++ x.ospfE2 ++ x.isisL1 ++ x.isisL2)

namespace Every

variable {P : Route → Prop}

@[simp] theorem append {a b : Array Route} : Every P (a ++ b) ↔ Every P a ∧ Every P b := by
  simp only [Every, Array.mem_append]
  exact ⟨fun h => ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩,
    fun h y hy => hy.elim (h.1 y) (h.2 y)⟩

@[simp] theorem empty : Every P #[] := by simp [Every]

theorem bestBy {key : Route → Nat × Nat} {rs : Array Route} (h : Every P rs) :
    Every P (LeanBatfish.bestBy key rs) := fun y hy => h y (mem_bestBy hy)

theorem filter {p : Route → Bool} {rs : Array Route} (h : Every P rs) :
    Every P (rs.filter p) := fun y hy => h y (Array.mem_filter.mp hy).1

theorem mainRib {rs : Array Route} (h : Every P rs) : Every P (Model.mainRib rs) :=
  fun y hy => h y (mem_mainRib hy)

theorem ite {c : Prop} [Decidable c] {a b : Array Route} (ha : Every P a) (hb : Every P b) :
    Every P (if c then a else b) := by
  split <;> assumption

theorem isisBest {rs : Array Route} (h : Every P rs) : Every P (Isis.best rs) :=
  fun y hy => h y (mem_bestBy hy)

theorem exposed {st : Bgp.RibSettings} {kept best : Array Route} (hk : Every P kept)
    (hb : Every P best) : Every P (Model.exposed st kept best) := by
  intro y hy
  rcases mem_exposed hy with hy | hy
  · exact hk y hy
  · exact hb y hy

/-- What `KeepsBlock` gives about each table. -/
theorem ofKeeps {block : Prefix → Bool} {U : Array Route} {x : RouterState}
    (h : KeepsBlock block U x) :
    Every (Fits block U) x.main ∧ Every (Fits block U) x.bgp ∧ Every (Fits block U) x.bgpBest ∧
      Every (fun y => ¬ InBlock block y) x.ospfIntra ∧
      Every (fun y => ¬ InBlock block y) x.ospfInter ∧
      Every (fun y => ¬ InBlock block y) x.ospfE1 ∧
      Every (fun y => ¬ InBlock block y) x.ospfE2 ∧
      Every (fun y => ¬ InBlock block y) x.isisL1 ∧
      Every (fun y => ¬ InBlock block y) x.isisL2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [append, and_assoc] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

end Every

/-- Closes goals made of `Every` facts about tables built from tables that satisfy them. -/
macro "every" : tactic => `(tactic|
  repeat' (first
    | with_reducible assumption
    | with_reducible apply And.intro
    | with_reducible rw [Every.append]
    | with_reducible apply Every.bestBy
    | with_reducible apply Every.isisBest
    | with_reducible apply Every.filter
    | with_reducible apply Every.mainRib
    | with_reducible apply Every.ite
    | with_reducible apply Every.exposed
    | with_reducible exact Every.empty))

/-- A route outside the block fits. -/
theorem fits_of_outside {block : Prefix → Bool} {U : Array Route} {r : Route}
    (h : ¬ InBlock block r) : Fits block U r := fun hr => absurd hr h

/-- Routes outside the block fit. -/
theorem Every.fits {block : Prefix → Bool} {U : Array Route} {rs : Array Route}
    (h : Every (fun y => ¬ InBlock block y) rs) : Every (Fits block U) rs :=
  fun y hy => fits_of_outside (h y hy)

/-! ## Checks on single routes -/

/-- The network is outside the block. -/
def outsideB (block : Prefix → Bool) (n : Prefix) : Bool := !block n

theorem outside_of_outsideB {block : Prefix → Bool} {n : Prefix} (h : outsideB block n = true) :
    ¬ block n = true := by
  intro hk
  rw [outsideB, hk] at h
  cases h

/-- Route `y` is outside the block or one of `U`. -/
def fitsB (block : Prefix → Bool) (U : Array Route) (y : Route) : Bool :=
  !block y.network || U.contains y

theorem fits_of_fitsB {block : Prefix → Bool} {U : Array Route} {y : Route}
    (h : fitsB block U y = true) : Fits block U y := by
  intro hy
  simp only [fitsB, Bool.or_eq_true, Bool.not_eq_true', Array.contains_iff_mem] at h
  rcases h with h | h
  · rw [hy] at h; cases h
  · exact h

/-- A step that may produce a route produces one that fits. -/
def fitsOpt (block : Prefix → Bool) (U : Array Route) : EvalM (Option Route) → Bool
  | .ok (some y) => fitsB block U y
  | _ => true

/-- A step that may produce a route produces none. -/
def noRoute : EvalM (Option Route) → Bool
  | .ok (some _) => false
  | _ => true

theorem fits_of_fitsOpt {block : Prefix → Bool} {U : Array Route} {e : EvalM (Option Route)}
    {y : Route} (h : fitsOpt block U e = true) (he : e = .ok (some y)) : Fits block U y := by
  subst he; exact fits_of_fitsB h

theorem noRoute_ok {e : EvalM (Option Route)} {y : Route} (h : noRoute e = true)
    (he : e = .ok (some y)) : False := by
  subst he; cases h

/-- Running `f` on every route of `U` in the block passes the test. -/
def inU (block : Prefix → Bool) (U : Array Route) (test : Route → Bool) : Bool :=
  U.all fun x => !block x.network || test x

theorem of_inU {block : Prefix → Bool} {U : Array Route} {test : Route → Bool}
    (h : inU block U test = true) {x : Route} (hx : x ∈ U) (hin : InBlock block x) :
    test x = true := by
  simp only [inU, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h x hx with h | h
  · rw [hin] at h; cases h
  · exact h

/-- A transformation that keeps networks maps a route that fits to one that fits, when the
routes of `U` in the block pass `test`, which says the result fits. -/
theorem fits_transform {block : Prefix → Bool} {U : Array Route} {f : Route → EvalM (Option Route)}
    (hnet : ∀ x y, f x = .ok (some y) → y.network = x.network)
    (hU : inU block U (fun x => fitsOpt block U (f x)) = true)
    {x y : Route} (hx : Fits block U x) (hy : f x = .ok (some y)) : Fits block U y := by
  intro hyin
  have hxin : InBlock block x := by
    show block x.network = true; rw [← hnet x y hy]; exact hyin
  exact fits_of_fitsOpt (of_inU hU (hx hxin) hxin) hy hyin

/-- A transformation that keeps networks maps a route that fits to none in the block, when
the routes of `U` in the block give no route. -/
theorem outside_transform {block : Prefix → Bool} {U : Array Route}
    {f : Route → EvalM (Option Route)}
    (hnet : ∀ x y, f x = .ok (some y) → y.network = x.network)
    (hU : inU block U (fun x => noRoute (f x)) = true)
    {x y : Route} (hx : Fits block U x) (hy : f x = .ok (some y)) : ¬ InBlock block y := by
  intro hyin
  have hxin : InBlock block x := by
    show block x.network = true; rw [← hnet x y hy]; exact hyin
  exact noRoute_ok (of_inU hU (hx hxin) hxin) hy

/-! ## OSPF and IS-IS -/

theorem ospfReceived_outside {block : Prefix → Bool} {r : Router} {X : Nat → RouterState}
    {table : RouterState → Array Route} {send : OspfLink → Route → EvalM (Option Route)}
    (hsend : ∀ l x y, send l x = .ok (some y) → y.network = x.network)
    (htable : ∀ l ∈ r.ospfLinks, Every (fun y => ¬ InBlock block y) (table (X l.sender)))
    {rs : Array Route} (h : r.ospfReceived X table send = .ok rs) :
    Every (fun y => ¬ InBlock block y) rs := by
  intro y hy
  obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect h hy
  obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
  show ¬ block y.network = true
  rw [hsend l x y (mem_ret_toArray hws hy)]
  exact htable l (Array.mem_toList_iff.mp hl) x (Array.mem_toList_iff.mp hx)

theorem ospfReceived_outside_spec {block : Prefix → Bool} {r : Router} {X : Nat → RouterState}
    {table : RouterState → Array Route} {send : OspfLink → Route → EvalM (Option Route)}
    (hsend : ∀ l x y, send l x = .ok (some y) → y.network = x.network)
    (htable : ∀ l ∈ r.ospfLinks, Every (fun y => ¬ InBlock block y) (table (X l.sender))) :
    ⦃⌜True⌝⦄ r.ospfReceived X table send ⦃⇓? rs => ⌜Every (fun y => ¬ InBlock block y) rs⌝⦄ :=
  except_spec fun _ h => ospfReceived_outside hsend htable h

/-- Redistribution into OSPF of what the main RIB holds in the block gives nothing. -/
def ospfOwnB (block : Prefix → Bool) (U : Array Route) (r : Router) : Bool :=
  match r.ospf, r.ospfExport with
  | some p, some pol =>
    p.generatedRoutes.all (outsideB block ·.network) &&
      inU block U (fun x => noRoute (Ospf.redistribute r.config p pol x))
  | _, _ => true

theorem ospfOwn_outside {block : Prefix → Bool} {U : Array Route} {r : Router} {p : OspfProcess}
    {old : RouterState} (hp : r.ospf = some p) (hc : ospfOwnB block U r = true)
    (hold : Every (Fits block U) old.main) :
    ⦃⌜True⌝⦄ r.ospfOwn p old ⦃⇓? rs => ⌜Every (fun y => ¬ InBlock block y) rs⌝⦄ := by
  refine except_spec fun rs h y hy => ?_
  unfold Router.ospfOwn at h
  split at h
  · simp [pure, Except.pure] at h; subst h; simp at hy
  · rename_i pol hpol
    simp only [ospfOwnB, hp, hpol, Bool.and_eq_true, Array.all_eq_true'] at hc
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i gens hgens
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect h hy
      have hred := mem_ret_toArray hws hy
      have hx : x ∈ old.main ∨ x ∈ gens := by simpa using hx
      rcases hx with hx | hx
      · exact outside_transform (fun _ _ h => ospfRedistribute_network h _ rfl) hc.2 (hold x hx) hred
      · obtain ⟨g, hg, zs, hzs, hx⟩ := mem_collect hgens hx
        show ¬ block y.network = true
        rw [ospfRedistribute_network hred y rfl, activate_network (mem_ret_toArray hzs hx)]
        exact outside_of_outsideB (hc.1 g (by simpa using hg))

theorem ospfStep_block {block : Prefix → Bool} {U : Array Route} {r : Router}
    {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route × Array Route × Array Route}
    (h : r.ospfStep X old = .ok res) (hlocal : Every (fun y => ¬ InBlock block y) r.ospfLocal)
    (hc : ospfOwnB block U r = true) (hold : KeepsBlock block U old)
    (hlinks : ∀ l ∈ r.ospfLinks, ∃ V, KeepsBlock block V (X l.sender)) :
    Every (fun y => ¬ InBlock block y) res.1 ∧ Every (fun y => ¬ InBlock block y) res.2.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.2.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.2.2.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.2.2.2 := by
  have hold' := Every.ofKeeps hold
  have hl := fun l hl => Every.ofKeeps (hlinks l hl).choose_spec
  cases hp : r.ospf with
  | none =>
    simp only [Router.ospfStep, hp, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | some p =>
    have hIntra := ospfReceived_outside_spec (X := X) (table := (·.ospfIntra))
      (send := fun l x => Ospf.sendIntra l.adj p x) (fun _ _ _ h => sendIntra_network h _ rfl)
      (fun l h => (hl l h).2.2.2.1)
    have hInter := ospfReceived_outside_spec (X := X) (table := (·.ospfInter))
      (send := fun l x => Ospf.sendInter l.adj l.senderAbr (Ospf.isAbr p) p x)
      (fun _ _ _ h => sendInter_network h _ rfl) (fun l h => (hl l h).2.2.2.2.1)
    have hE1 := ospfReceived_outside_spec (X := X) (table := (·.ospfE1))
      (send := fun l x => do
        return (← Ospf.sendE1 l.adj p x).filter (Ospf.acceptsExternal r.config.hostname ·))
      (fun l x y h => by
        cases he : Ospf.sendE1 l.adj p x with
        | error e => simp [he, bind, Except.bind] at h
        | ok o =>
          simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          exact sendE1_network he y (Option.eq_some_of_filter_eq_some h ▸ by
            cases o <;> simp_all [Option.filter])) (fun l h => (hl l h).2.2.2.2.2.1)
    have hE2 := ospfReceived_outside_spec (X := X) (table := (·.ospfE2))
      (send := fun l x => do
        return (← Ospf.sendE2 l.adj p x).filter (Ospf.acceptsExternal r.config.hostname ·))
      (fun l x y h => by
        cases he : Ospf.sendE2 l.adj p x with
        | error e => simp [he, bind, Except.bind] at h
        | ok o =>
          simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          exact sendE2_network he y (Option.eq_some_of_filter_eq_some h ▸ by
            cases o <;> simp_all [Option.filter])) (fun l h => (hl l h).2.2.2.2.2.2.1)
    have hOwn := ospfOwn_outside (old := old) hp hc hold'.1
    refine except_result (Q := fun res => Every (fun y => ¬ InBlock block y) res.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.1 ∧ Every (fun y => ¬ InBlock block y) res.2.2.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.2.2.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.2.2.2) ?_ h
    unfold Router.ospfStep
    simp only [hp]
    mvcgen [hIntra, hInter, hE1, hE2, hOwn]
    obtain ⟨_, _, _, h4, _, _, _, _, _⟩ := hold'
    have h4' : Every (fun y => ¬ InBlock block y) (old.ospfIntra.map Ospf.intraToInter) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
      exact h4 x hx
    every

/-- Redistribution into IS-IS of what the main RIB holds in the block gives nothing. -/
def isisOwnB (block : Prefix → Bool) (U : Array Route) (r : Router) : Bool :=
  match r.isis, r.isisExport with
  | some p, some pol => inU block U (fun x => noRoute (Isis.redistribute r.config p pol x))
  | _, _ => true

theorem isisOwn_outside {block : Prefix → Bool} {U : Array Route} {r : Router} {p : IsisProcess}
    {old : RouterState} {rs : Array Route} (hp : r.isis = some p) (hc : isisOwnB block U r = true)
    (h : r.isisOwn p old = .ok rs) (hold : Every (Fits block U) old.main) :
    Every (fun y => ¬ InBlock block y) rs := by
  unfold Router.isisOwn at h
  split at h
  · simp [pure, Except.pure] at h; subst h; simp
  · rename_i pol hpol
    simp only [isisOwnB, hp, hpol] at hc
    intro y hy
    obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect h hy
    exact outside_transform (fun _ _ h => isisRedistribute_network h) hc
      (hold x (Array.mem_toList_iff.mp hx)) (mem_ret_toArray hws hy)

theorem isisReceived_outside {block : Prefix → Bool} {net : Array Router}
    {r : Router} {X : Nat → RouterState} {level : IsisLevel} {admin : RoutingProtocol → Nat}
    {rs : Array Route} (h : r.isisReceived net X level admin = .ok rs)
    (hlinks : ∀ l ∈ r.isisLinks, ∃ V, KeepsBlock block V (X l.sender)) :
    Every (fun y => ¬ InBlock block y) rs := by
  intro y hy
  obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect h hy
  have hk := Every.ofKeeps (hlinks l (Array.mem_toList_iff.mp hl)).choose_spec
  simp only [] at hzs
  by_cases hlev : (l.adj.level != level) = true
  · simp [hlev, pure, Except.pure] at hzs; subst hzs; simp at hy
  · simp only [hlev, Bool.false_eq_true, ↓reduceIte] at hzs
    cases hk' : net[l.sender]? with
    | none => simp [hk', throw, throwThe, MonadExceptOf.throw] at hzs
    | some k =>
      simp only [hk'] at hzs
      cases hp : k.isis with
      | none => simp [hp, pure, Except.pure] at hzs; subst hzs; simp at hy
      | some kp =>
        simp only [hp] at hzs
        obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs
        -- IS-IS sends and receives routes with their networks.
        obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
        show ¬ block x.network = true
        unfold Isis.sent at hx
        split at hx
        · exact hk.2.2.2.2.2.2.2.1 x hx
        · split at hx
          · rcases Array.mem_append.mp hx with hx | hx
            · exact hk.2.2.2.2.2.2.2.2 x hx
            · obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp hx
              exact hk.2.2.2.2.2.2.2.1 w (Array.mem_filter.mp hw).1
          · exact hk.2.2.2.2.2.2.2.2 x hx

theorem isisStep_block {block : Prefix → Bool} {U : Array Route} {net : Array Router} {r : Router}
    {X : Nat → RouterState} {old : RouterState} {res : Array Route × Array Route × Array Route}
    (h : r.isisStep net X old = .ok res)
    (hlocal1 : Every (fun y => ¬ InBlock block y) r.isisLocal1)
    (hlocal2 : Every (fun y => ¬ InBlock block y) r.isisLocal2)
    (hc : isisOwnB block U r = true) (hold : KeepsBlock block U old)
    (hlinks : ∀ l ∈ r.isisLinks, ∃ V, KeepsBlock block V (X l.sender)) :
    Every (fun y => ¬ InBlock block y) res.1 ∧ Every (fun y => ¬ InBlock block y) res.2.1 ∧
      Every (fun y => ¬ InBlock block y) res.2.2 := by
  unfold Router.isisStep at h
  cases hp : r.isis with
  | none => simp [hp, pure, Except.pure] at h; subst h; simp
  | some p =>
    simp only [hp] at h
    obtain ⟨admin, _, h⟩ := bind_ok h
    obtain ⟨ext, hext, h⟩ := bind_ok h
    obtain ⟨rec1, hrec1, h⟩ := bind_ok h
    obtain ⟨rec2, hrec2, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have he := isisOwn_outside hp hc hext (Every.ofKeeps hold).1
    have h1 := isisReceived_outside hrec1 hlinks
    have h2 := isisReceived_outside hrec2 hlinks
    have l1 : Every (fun y => ¬ InBlock block y)
        (Isis.best (r.isisLocal1 ++ (if p.level1 then ext else #[]) ++ rec1)) := by every
    have l2 : Every (fun y => ¬ InBlock block y) (Isis.level2Table admin p
        (r.isisLocal2 ++ (if p.level1 then #[] else ext)) rec2
        (Isis.best (r.isisLocal1 ++ (if p.level1 then ext else #[]) ++ rec1))) := by
      unfold Isis.level2Table
      split <;> every
    refine ⟨l1, l2, ?_⟩
    unfold Isis.mainRibRoutes
    every

/-! ## BGP -/

/-- What router `k` sends over session `s` (seen from `k`) of a route `x` in the block,
imported by a router with configuration `c` over session `s'`, fits that router's `U`. -/
def sendFitsB (block : Prefix → Bool) (U : Array Route) (k : Router) (s : Bgp.Session)
    (c : Configuration) (s' : Bgp.Session) (x : Route) : Bool :=
  let imp : EvalM (Option Route) → Bool := fun e => match e with
    | .ok (some y) => fitsOpt block U (Bgp.importRoute c s' y)
    | _ => true
  imp (Bgp.exportRoute k.config s x) &&
    (x.isBgpRoute || imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- The redistribution policies of a BGP process, as `Router.bgpStep` uses them. -/
def bgpOrigination (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

/-- The checks for BGP at router `r`. -/
def bgpBlockB (N : Network) (block : Prefix → Bool) (U : Nat → Array Route)
    (menu : Nat → Ip → Array Route) (r : Router) : Bool :=
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p =>
      p.aggregates.all (outsideB block ·.network) &&
      (bgpOrigination r.config p).all fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => inU block (U r.index) fun x =>
            fitsOpt block (U r.index) (Bgp.redistribute r.config p pol mech x)
        | none => true
    | none => true) &&
  r.externalPeers.all (fun (ip, s) =>
    (menu r.index ip).all fun x => fitsOpt block (U r.index) (Bgp.importRoute r.config s x)) &&
  r.bgpLinks.all fun l =>
    match N.routers[l.sender]? with
    | some k =>
      !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
        inU block (U l.sender) (sendFitsB block (U r.index) k l.session.reverse r.config l.session)
    | none => true

/-- The routes router `k` sends over `s`, imported over `s'` by a router with configuration
`c`, fit, when `k` keeps the block in `U` and the checks pass. -/
theorem received_fits {block : Prefix → Bool} {U Uk : Array Route} {k : Router} {ks : RouterState}
    {s : Bgp.Session} {c : Configuration} {s' : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hk : KeepsBlock block Uk ks)
    (hadd : s.additionalPaths = false)
    (hgen : ∀ g ∈ s.localEnd.peer.generatedRoutes, outsideB block g.network = true)
    (hU : inU block Uk (sendFitsB block U k s c s') = true)
    {y z : Route} (hy : y ∈ ys) (hz : Bgp.importRoute c s' y = .ok (some z)) : Fits block U z := by
  have hk' := Every.ofKeeps hk
  have hzy : z.network = y.network := (importRoute_network hz).1
  -- A route that gets imported fits if the route it was exported from fits.
  have hfrom : ∀ x, Fits block Uk x → ∀ e : EvalM (Option Route),
      (e = Bgp.exportRoute k.config s x ∨ (x.isBgpRoute = false ∧ e = Bgp.exportMainRibRoute
        k.config s x fun g => (Array.find? (fun x => x.network == g.network)
          k.vrf.generatedRoutes).bind fun gr => gr.attributePolicy.bind k.config.routingPolicies.find?)) →
      e = .ok (some y) → y.network = x.network → Fits block U z := by
    intro x hx e he hey hnet hzin
    have hxin : InBlock block x := by
      show block x.network = true; rw [← hnet, ← hzy]; exact hzin
    have ht := of_inU hU (hx hxin) hxin
    simp only [sendFitsB, Bool.and_eq_true, Bool.or_eq_true] at ht
    rcases he with he | ⟨hb, he⟩
    · rw [← he, hey] at ht
      exact fits_of_fitsOpt (by simpa using ht.1) hz hzin
    · rcases ht.2 with hb' | ht2
      · rw [hb] at hb'; cases hb'
      · rw [← he, hey] at ht2
        exact fits_of_fitsOpt (by simpa using ht2) hz hzin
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
              have hxfit : Fits block Uk x := by
                have hx := Array.mem_toList_iff.mp hx
                split at hx
                · exact Every.exposed hk'.2.1 hk'.2.2.1 x hx
                · exact hk'.2.2.1 x hx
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
                exact hfrom x (hk'.1 x (Array.mem_toList_iff.mp hx)) _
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
          refine fits_of_outside ?_
          show ¬ block z.network = true
          rw [hzy, (exportRoute_network ho).1, fromGenerated_network hb, activate_network hgr]
          exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hg))

/-- The candidates `Router.bgpStep` selects among, for the router's BGP process `p`. -/
def Router.bgpCandidates (net : Array Router) (r : Router) (p : BgpProcess) (X : Nat → RouterState)
    (old : RouterState) (oldMain : Rib) (input : Input) : EvalM (Array Route) := do
  let c := r.config
  let st := Bgp.ribSettings p
  let policies : List (Option String × OriginMechanism) :=
    if c.exportBgpFromBgpRib then
      [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
    else [(p.redistributionPolicy, .redistribute)]
  let originated ← Router.collect policies fun (name, mech) =>
    match name.bind c.routingPolicies.find? with
    | none => pure #[]
    | some pol => Router.collect old.main.toList fun x =>
      return (← Bgp.redistribute c p pol mech x).toArray
  let announced ← Router.collect r.announcements.toList fun a =>
    return (← Bgp.announcementRoute c p a).toArray
  let received ← Router.collect r.bgpLinks.toList fun l => do
    let some k := net[l.sender]? | throw "BGP session from an unknown router"
    Router.collect (← k.exports (X l.sender) l.session.reverse).toList fun x =>
      return (← Bgp.importRoute c l.session x).toArray
  let external ← Router.collect input.toList fun (ip, x) =>
    match r.externalPeers.find? (·.1 == ip) with
    | none => pure #[]
    | some (_, s) => return (← Bgp.importRoute c s x).toArray
  let resolved := (announced ++ received ++ external).filter fun x =>
    match x.nextHop with
    | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
    | _ => true
  let contributors := if c.generateBgpAggregatesFromMainRib then old.main
    else exposed st old.bgp old.bgpBest
  let aggregates ← Bgp.aggregateRoutes c p contributors oldMain
  return evictSameSource (localBest p originated ++ resolved ++ aggregates)

theorem Router.bgpStep_cands {net : Array Router} {r : Router} {p : BgpProcess}
    (hp : r.bgp = some p) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {res : Array Route × Array Route}
    (h : r.bgpStep net X old oldMain input = .ok res) :
    ∃ cands, r.bgpCandidates net p X old oldMain input = .ok cands ∧
      res = selectBgp (Bgp.ribSettings p) oldMain old.bgp cands := by
  unfold Router.bgpStep at h
  simp only [hp] at h
  obtain ⟨originated, h1, h⟩ := bind_ok h
  obtain ⟨announced, h2, h⟩ := bind_ok h
  obtain ⟨received, h3, h⟩ := bind_ok h
  obtain ⟨external, h4, h⟩ := bind_ok h
  obtain ⟨aggs, h5, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨_, ?_, rfl⟩
  unfold Router.bgpCandidates
  simp only [bind, Except.bind, pure, Except.pure] at h1 h2 h3 h4 h5 ⊢
  simp only [h2, h5]
  erw [h1]
  erw [h3]
  erw [h4]
  rfl

theorem bgpCandidates_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {p : BgpProcess} (hp : r.bgp = some p) {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    (hc : bgpBlockB N block U menu r = true) (hold : KeepsBlock block (U r.index) old)
    (hinput : ∀ a ∈ input, InBlock block a.2 → a.2 ∈ menu r.index a.1)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    Every (Fits block (U r.index)) cands := by
  have hold' := Every.ofKeeps hold
  simp only [bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hc
  obtain ⟨⟨⟨hann, hbgp⟩, hext⟩, hlk⟩ := hc
  unfold Router.bgpCandidates at h
  rw [hp] at hbgp
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hbgp
  obtain ⟨hagg, horigc⟩ := hbgp
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have horig' : Every (Fits block (U r.index)) originated := by
    intro y hy
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hy
    have hc := List.all_eq_true.mp horigc (name, mech) (by simpa [bgpOrigination] using hnm)
    simp only [] at hzs hc
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      rw [hpol] at hc
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact fits_transform (fun _ _ h => redistribute_network h) hc
        (hold'.1 x (Array.mem_toList_iff.mp hx)) (mem_ret_toArray hws hy)
  have hannd' : Every (Fits block (U r.index)) announced := by
    intro y hy
    obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
    refine fits_of_outside ?_
    show ¬ block y.network = true
    rw [announcementRoute_network (mem_ret_toArray hzs hy)]
    exact outside_of_outsideB (hann a (Array.mem_toList_iff.mp ha))
  have hrecv' : Every (Fits block (U r.index)) received := by
    intro y hy
    obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
    have hl := Array.mem_toList_iff.mp hl
    split at hzs
    · rename_i k hk
      have hc := hlk l hl
      rw [hk] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hc
      obtain ⟨⟨hadd, hgen⟩, hU⟩ := hc
      obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact received_fits hxs (hlinks l hl) hadd hgen hU (Array.mem_toList_iff.mp hx)
        (mem_ret_toArray hws hy)
    · simp [throw, throwThe, MonadExceptOf.throw] at hzs
  have hextl' : Every (Fits block (U r.index)) external := by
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
      have := hext (ip', s) hmem
      simp only [] at this
      exact fits_of_fitsOpt (this x (by rw [hip]; exact hxm)) himp hyin
  have haggs' : Every (Fits block (U r.index)) aggs := by
    intro y hy
    obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network haggs y hy
    refine fits_of_outside ?_
    show ¬ block y.network = true
    rw [hnet]; exact outside_of_outsideB (hagg a ha)
  have hcands : Every (Fits block (U r.index)) (evictSameSource (localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)) := by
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
  exact hcands

theorem bgpStep_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {res : Array Route × Array Route}
    (h : r.bgpStep N.routers X old oldMain input = .ok res)
    (hc : bgpBlockB N block U menu r = true) (hold : KeepsBlock block (U r.index) old)
    (hinput : ∀ a ∈ input, InBlock block a.2 → a.2 ∈ menu r.index a.1)
    (hlinks : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    Every (Fits block (U r.index)) res.1 ∧ Every (Fits block (U r.index)) res.2 := by
  cases hp : r.bgp with
  | none =>
    unfold Router.bgpStep at h
    simp [hp, pure, Except.pure] at h; subst h; simp
  | some p =>
    obtain ⟨cands, hc', rfl⟩ := Router.bgpStep_cands hp h
    have hcands := bgpCandidates_block hp hc' hc hold hinput hlinks
    exact ⟨fun y hy => hcands y (mem_selectBgp (Or.inl hy)),
      fun y hy => hcands y (mem_selectBgp (Or.inr hy))⟩

/-! ## A router's update -/

/-- The checks on router `r`. -/
def Network.blockRouterCheck (N : Network) (block : Prefix → Bool) (U : Nat → Array Route)
    (menu : Nat → Ip → Array Route) (r : Router) : Bool :=
  r.base.all (fitsB block (U r.index)) && r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) && r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  ospfOwnB block (U r.index) r && isisOwnB block (U r.index) r && bgpBlockB N block U menu r

theorem every_outside_of_all {block : Prefix → Bool} {rs : Array Route}
    (h : rs.all (outsideB block ·.network) = true) : Every (fun y => ¬ InBlock block y) rs := by
  intro y hy
  simp only [Array.all_eq_true'] at h
  exact outside_of_outsideB (h y hy)

theorem step_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route}
    {N : Network} {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step N.routers X input = .ok st) (hc : N.blockRouterCheck block U menu r = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hinput : ∀ a ∈ input, InBlock block a.2 → a.2 ∈ menu r.index a.1)
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hbgp : ∀ l ∈ r.bgpLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    KeepsBlock block (U r.index) st := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbase, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospfc⟩, hisisc⟩, hbgpc⟩ := hc
  unfold Router.step at h
  obtain ⟨⟨oi, oe, e1, e2, om⟩, hospfStep, h⟩ := bind_ok h
  have ho := ospfStep_block hospfStep (every_outside_of_all hol) hospfc hold
    (fun l hl => ⟨_, hospf l hl⟩)
  simp only [] at h
  obtain ⟨⟨i1, i2, im⟩, hisisStep, h⟩ := bind_ok h
  have hi := isisStep_block hisisStep (every_outside_of_all hi1) (every_outside_of_all hi2)
    hisisc hold (fun l hl => ⟨_, hisis l hl⟩)
  simp only [] at h
  obtain ⟨⟨kept, best⟩, hbgpStep, h⟩ := bind_ok h
  have hb := bgpStep_block hbgpStep hbgpc hold hinput hbgp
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
  have hbase' : Every (Fits block (U r.index)) r.base := by
    intro y hy
    simp only [Array.all_eq_true'] at hbase
    exact fits_of_fitsB (hbase y hy)
  have hexp : Every (Fits block (U r.index)) (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) kept best
      | none => #[]) := by
    split
    · exact Every.exposed h6 h7
    · simp
  refine ⟨?_, ?_⟩
  · simp only [Every.append]
    refine ⟨⟨Every.mainRib ?_, h6⟩, h7⟩
    simp only [Every.append]
    exact ⟨⟨⟨⟨⟨hbase', hstat''.fits⟩, hgens'.fits⟩, h5.fits⟩, h10.fits⟩, Every.filter hexp⟩
  · show Every _ (_ ++ _ ++ _ ++ _ ++ _ ++ _)
    every

/-! ## Empty tables -/

theorem keepsBlock_empty {block : Prefix → Bool} {U : Array Route} : KeepsBlock block U {} := by
  constructor <;> simp [Every]

/-! ## What a router sends in the block -/

/-- Every route a router sends over session `s` in the block is the export of a route of `U` in
the block (`Bgp.exportRoute`, or for a route of the main RIB that is not a BGP route,
`Bgp.exportMainRibRoute`), when its best paths and main-RIB routes in the block are among `U`,
`s` does not send additional paths, and the routes generated for its neighbor are outside the
block. -/
theorem exports_inBlock {block : Prefix → Bool} {U : Array Route} {k : Router} {ks : RouterState}
    {s : Bgp.Session} {ys : Array Route} (h : k.exports ks s = .ok ys)
    (hbest : Every (Fits block U) ks.bgpBest) (hmainU : Every (Fits block U) ks.main)
    (hadd : s.additionalPaths = false)
    (hgen : ∀ g ∈ s.localEnd.peer.generatedRoutes, outsideB block g.network = true)
    {y : Route} (hy : y ∈ ys) (hyin : InBlock block y) :
    ∃ x ∈ U, InBlock block x ∧ (Bgp.exportRoute k.config s x = .ok (some y) ∨
      (x.isBgpRoute = false ∧ Bgp.exportMainRibRoute k.config s x (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some y))) := by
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
              have hxfit : Fits block U x := by
                have hx := Array.mem_toList_iff.mp hx
                rw [hadd] at hx
                exact hbest x hx
              have hxin : InBlock block x := by
                show block x.network = true; rw [← (exportRoute_network ho').1]; exact hyin
              exact ⟨x, hxfit hxin, hxin, Or.inl ho'⟩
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
                have hxin : InBlock block x := by
                  show block x.network = true; rw [← (exportMainRibRoute_network ho').1]; exact hyin
                exact ⟨x, hmainU x (Array.mem_toList_iff.mp hx) hxin, hxin,
                  Or.inr ⟨by simpa using hb, ho'⟩⟩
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
          have hyy : y = y' := by simpa using hy
          exfalso
          apply outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hg))
          have : block y'.network = true := hyy ▸ hyin
          show block g.network = true
          rwa [show y'.network = g.network by
            rw [(exportRoute_network ho).1, fromGenerated_network hb, activate_network hgr]] at this

end LeanBatfish.Model
