import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Pigeon

/-!
# The computed facts about the fat tree with 40 pods (policy `guarded`)

* `Ut`: for each router, the routes for the destination it can ever hold: the closure of the
  routes it originates under export and import along its sessions (and redistribution).
* The checks, all computed by `allChecks`: the block checks of `Ut`, the valley-free check of
  every route of `Ut`, and, for each edge router, 20 link-disjoint chains of sessions from
  `edge0_0` along which every route of `Ut` passes.
-/

namespace FatTree.Trial.K40

open LeanBatfish LeanBatfish.Model

variable (net : Network) (U : Nat → Array Route)

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-! ## The routes for the destination -/

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

/-- What `k` sends of `x` over `s`, imported over `s'` by a router with configuration `c`
(as `sendFitsB` checks it). -/
def sendR (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  let imp : EvalM (Option Route) → Array Route := fun e => match e with
    | .ok (some y) => optR (Bgp.importRoute c s' y)
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- The routes router `r` gets from the new routes `D` of the last round. -/
def gen (D : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut out := #[]
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol => for x in D[r.index]! do
          if blk x.network then out := out ++ optR (Bgp.redistribute r.config p pol mech x)
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match net.routers[l.sender]? with
    | some k => for x in D[l.sender]! do
        if blk x.network then out := out ++ sendR k l.session.reverse r.config l.session x
    | none => pure ()
  return out

def addNew (U : Array Route) (xs : Array Route) : Array Route × Array Route :=
  xs.foldl (init := (U, #[])) fun (u, d) x => if u.contains x then (u, d) else (u.push x, d.push x)

def loop (U D : Array (Array Route)) : Nat → Array (Array Route)
  | 0 => U
  | fuel + 1 =>
    let res := net.routers.map fun r => addNew U[r.index]! (gen net D r)
    let U' := res.map (·.1)
    let D' := res.map (·.2)
    if D'.all (·.isEmpty) then U' else loop U' D' fuel

def closure : Array (Array Route) :=
  let U0 := net.routers.map fun r => (r.base.filter (blk ·.network))
  loop net U0 U0 12

def Utab : Array (Array Route) := closure FatTree.Guarded.K40.network

def Ut (i : Nat) : Array Route := Utab[i]?.getD #[]

def menu (_ : Nat) (_ : Ip) : Array Route := #[]

/-! ## Valley-free routes -/

/-- `pathTiers`, with the tiers of ASes given by `f`. -/
def tiersWith (f : Nat → Option Nat) (host : String) (r : Route) : Option (List Nat) := do
  let ts ← r.asPath.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => f a
    | _, _ => none
  let t ← tier host
  pure (ts ++ [t])

/-- The tier of an AS by its number in the fat tree's numbering. -/
def tierNum (a : Nat) : Option Nat :=
  some (if 4200100000 ≤ a then 2 else if a % 1000 / 100 == 1 then 1 else 0)

/-- The ASes of the routers. -/
def asList : Array Nat := (List.finRange net.size).toArray.filterMap (asOf net)

def tierF (asl : Array Nat) (a : Nat) : Option Nat :=
  if asl.contains a then tierNum a else tierOfAs net a

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyB (asl : Array Nat) (host : String) (r : Route) : Bool :=
  match tiersWith (tierF net asl) host r with
  | some l => upDownB l
  | none => false

/-! ## Liveness checks -/

/-- Router `r`, over session `l`, receives every route of `U` in the block its neighbor
may hold, with a next hop its base routes resolve. -/
def transferB (r : Router) (l : BgpLink) : Bool :=
  match net.routers[l.sender]? with
  | some k =>
    (match k.bgp with | some _ => true | none => false) && !l.session.reverse.additionalPaths &&
    k.config.exportBgpFromBgpRib &&
    (U l.sender).all fun x => !blk x.network || (!x.nonRouting && x.admin == 0) ||
      (match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some e) => (match Bgp.importRoute r.config l.session e with
            | .ok (some z) => blk z.network && resolvesByBase r z
            | _ => false)
        | _ => false)
  | none => false

/-- A router that does not originate the destination, and passes on what it selects. -/
def relayB (r : Router) : Bool :=
  r.base.all (outsideB blk ·.network) &&
  (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
  (U r.index).all fun y => !blk y.network || (!y.nonRouting && y.admin != 0)

/-- Router `v`. -/
def rt (v : Fin net.size) : Router := net.routers[v]

def linkOkB (u v : Fin net.size) : Bool :=
  (rt net v).bgpLinks.any fun l => l.sender == u.val && transferB net U (rt net v) l

/-- A chain of sessions from `u` through the routers of `P`. -/
def chainB (u : Fin net.size) : List (Fin net.size) → Bool
  | [] => true
  | v :: P => linkOkB net U u v && relayB U (rt net v) && chainB v P

/-- The links of a chain from `u`. -/
def links (u : Fin net.size) : List (Fin net.size) → List (Fin net.size × Fin net.size)
  | [] => []
  | v :: P => (u, v) :: links v P

/-- The origin `edge0_0` originates the destination, and all its routes for it are its own or
its connected route. -/
def originB (r : Router) (U : Array Route) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
    r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
    r.bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    (r.base.any fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (match Bgp.redistribute r.config p pol mech c with
            | .ok (some y) => blk y.network
            | _ => false)
        | none => false) &&
    U.all fun b => !blk b.network || b.bgp.map (·.receivedFrom) == some .self ||
      (!b.nonRouting && b.admin == 0)


/-! ## What the checks give -/

theorem transferB_sound {r : Router} {l : BgpLink} (h : transferB net U r l = true) :
    ∃ k pk, net.routers[l.sender]? = some k ∧ k.bgp = some pk ∧
      l.session.reverse.additionalPaths = false ∧ k.config.exportBgpFromBgpRib = true ∧
      ∀ x ∈ U l.sender, blk x.network = true → (x.nonRouting = true ∨ x.admin ≠ 0) → ∃ e z,
        Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
        Bgp.importRoute r.config l.session e = .ok (some z) ∧ blk z.network = true ∧
        resolvesByBase r z = true := by
  unfold transferB at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
    obtain ⟨⟨⟨hb, hap⟩, hexp⟩, hall⟩ := h
    split at hb
    · rename_i pk hpk
      refine ⟨k, pk, hk, hpk, hap, hexp, fun x hx hxb hxa => ?_⟩
      have h := hall x hx
      rw [hxb] at h
      simp only [Bool.not_true, Bool.false_or] at h
      cases h1 : (!x.nonRouting && x.admin == 0)
      · rw [h1, Bool.false_or] at h
        split at h
        · rename_i e he
          split at h
          · rename_i z hz
            simp only [Bool.and_eq_true] at h
            exact ⟨e, z, he, hz, h.1, h.2⟩
          · cases h
        · cases h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
        rcases hxa with h2 | h2
        · rw [h1.1] at h2; cases h2
        · exact absurd h1.2 h2
    · cases hb
  · cases h

theorem relayB_sound {r : Router} (h : relayB U r = true) :
    r.base.all (outsideB blk ·.network) = true ∧ (∃ p, r.bgp = some p) ∧
      (∀ p, r.bgp = some p → (Bgp.ribSettings p).multipath = false) ∧
      ∀ y ∈ U r.index, blk y.network = true → y.nonRouting = false ∧ y.admin ≠ 0 := by
  unfold relayB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hbase, hmp⟩, hU⟩ := h
  simp only [Array.all_eq_true'] at hU
  refine ⟨hbase, ?_, ?_, fun y hy hyb => ?_⟩
  · split at hmp
    · exact ⟨_, ‹_›⟩
    · cases hmp
  · intro p hp
    rw [hp] at hmp
    simpa using hmp
  · have h := hU y hy
    rw [hyb] at h
    simpa using h

theorem linkOkB_sound {u v : Fin net.size} (h : linkOkB net U u v = true) :
    ∃ l ∈ (rt net v).bgpLinks, l.sender = u.val ∧ transferB net U (rt net v) l = true := by
  unfold linkOkB at h
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨l, hl, h1, h2⟩ := h
  exact ⟨l, hl, h1, h2⟩

theorem originB_sound {r : Router} {V : Array Route} (h : originB r V = true) :
    ∃ p, r.bgp = some p ∧ r.config.keepsAdmin = true ∧ r.announcements = #[] ∧
    p.aggregates = #[] ∧
    (∀ e ∈ r.externalPeers, 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
    (∀ l ∈ r.bgpLinks, 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) ∧
    (∃ c ∈ r.base, c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 ∧
      ∃ name mech, (name, mech) ∈ bgpOrigination r.config p ∧ ∃ pol,
        name.bind r.config.routingPolicies.find? = some pol ∧ ∃ y,
        Bgp.redistribute r.config p pol mech c = .ok (some y) ∧ blk y.network = true) ∧
    ∀ b ∈ V, blk b.network = true → b.bgp.map (·.receivedFrom) = some .self ∨
      (b.nonRouting = false ∧ b.admin = 0) := by
  unfold originB at h
  split at h
  · cases h
  · rename_i p hp
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩, hany⟩, hall⟩ := h
    simp only [Array.isEmpty_iff] at hann hagg
    simp only [Array.all_eq_true', decide_eq_true_eq] at hext hlink
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.any_eq_true] at hany
    obtain ⟨c, hc, ⟨⟨hnr, ha⟩, hm⟩, ⟨name, mech⟩, hpol, hy⟩ := hany
    refine ⟨p, hp, hka, hann, hagg, fun e he => hext e he, fun l hl => hlink l hl,
      ⟨c, hc, hnr, ha, hm, name, mech, hpol, ?_⟩, fun b hb hbb => ?_⟩
    · split at hy
      · rename_i pol hpol'
        split at hy
        · rename_i y hy'
          exact ⟨pol, hpol', y, hy', hy⟩
        · cases hy
      · cases hy
    · simp only [Array.all_eq_true'] at hall
      have h := hall b hb
      rw [hbb] at h
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true'] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h

theorem upDownB_sound {l : List Nat} (h : upDownB l = true) : UpThenDown l := by
  unfold upDownB at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem tierF_eq (hc : (asList net).all (fun a => tierOfAs net a == tierNum a) = true) :
    tierF net (asList net) = tierOfAs net := by
  funext a
  unfold tierF
  split
  · rename_i ha
    simp only [Array.all_eq_true', beq_iff_eq] at hc
    exact (hc a (Array.contains_iff_mem.mp ha)).symm
  · rfl

theorem valleyB_sound (hc : (asList net).all (fun a => tierOfAs net a == tierNum a) = true)
    {i : Fin net.size} {r : Route} (h : valleyB net (asList net) (hostOf net i) r = true) :
    ValleyFree net i r := by
  unfold valleyB at h
  rw [tierF_eq net hc] at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upDownB_sound h⟩
  · cases h

end FatTree.Trial.K40
