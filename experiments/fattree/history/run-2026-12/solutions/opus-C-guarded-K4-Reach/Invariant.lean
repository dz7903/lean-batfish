import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Lemmas

/-!
# The invariant: every router keeps the destination's routes within its interface

`KeepsBlockP` with the interface `I` of each router's role. An update keeps it
(`step_blockP`): the links' conditions are those of the table, proved by the solver
(`links_vc`), and the redistribution of `edge0_0` is `redist_keep`.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Smt LeanBatfish.Staged
  Std.WP

/-- The interface of router `n`. -/
def P (n : Nat) : Route → Prop := I (roleOf n)

/-- The structural facts about router `v`, from `routerFacts`. -/
structure RF (v : Fin network.size) : Prop where
  index : network.routers[v].index = v.val
  ospf : network.routers[v].ospf = none
  isis : network.routers[v].isis = none
  statics : network.routers[v].conditionalStatics = #[]
  gens : network.routers[v].vrf.generatedRoutes = #[]
  ospfLocal : network.routers[v].ospfLocal = #[]
  isisLocal1 : network.routers[v].isisLocal1 = #[]
  isisLocal2 : network.routers[v].isisLocal2 = #[]
  ospfLinks : network.routers[v].ospfLinks = #[]
  isisLinks : network.routers[v].isisLinks = #[]
  anns : network.routers[v].announcements = #[]
  ext : network.routers[v].externalPeers = #[]
  keepsAdmin : network.routers[v].config.keepsAdmin = true
  exportBgp : network.routers[v].config.exportBgpFromBgpRib = true
  bgp : ∃ p, network.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
    (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ network.routers[v].bgpLinks, l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧ l.sender < 20 ∧ l.sender ≠ v.val ∧
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
    ∃ c ∈ network.routers[v].base, c.network = Prefix.make l.session.remoteIp (31 : Fin 33) ∧
      c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false
  nonFwd : ∀ c ∈ network.routers[v].base, c.nonForwarding = false
  baseBlk : ∀ c ∈ network.routers[v].base, blk c.network = true →
    v.val = 12 ∧ c.bgp = none ∧ c.generated = false ∧ c.protocol = .connected
  dstBase : v.val = 12 → ∃ c ∈ network.routers[v].base, c.network = dstP ∧ c.admin = 0 ∧
    c.metric = 0 ∧ c.nonRouting = false

theorem rf (v : Fin network.size) : RF v := by
  have h := routerFacts_all v
  simp only [routerFacts, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Array.all_eq_true', Array.any_eq_true', decide_eq_true_eq,
    Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, ho⟩, hi⟩, hcs⟩, hg⟩, hol⟩, hil1⟩, hil2⟩, holk⟩, hilk⟩, hann⟩,
    hext⟩, hka⟩, hexp⟩, hbgp⟩, hlinks⟩, hnf⟩, hblk⟩, hdst⟩ := h
  refine ⟨hidx, ho, hi, hcs, hg, hol, hil1, hil2, holk, hilk, hann, hext, hka, hexp, ?_, ?_, hnf,
    ?_, ?_⟩
  · revert hbgp
    cases network.routers[v].bgp with
    | none => simp
    | some p =>
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true']
      exact fun h => ⟨p, rfl, h.1, h.2⟩
  · intro l hl
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, c, hc, ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩⟩ := hlinks l hl
    exact ⟨h1, h2, h3, h4, h5, c, hc, h6, h7, h8, h9⟩
  · intro c hc hb
    have := hblk c hc
    rcases this with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rw [hb] at h; cases h
    · exact ⟨h1, h2, h3, h4⟩
  · intro h12
    rcases hdst with h | ⟨c, hc, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    · exact absurd h12 h
    · exact ⟨c, hc, h1, h2, h3, h4⟩

theorem size20 (v : Fin network.size) : v.val < 20 := size_eq ▸ v.isLt

theorem roleOf_e00 {n : Nat} (h : roleOf n = .e00) : n = 12 := by
  unfold roleOf at h
  split at h
  · assumption
  · repeat (first | (split at h <;> try cases h) | cases h)

theorem J_bgp {ρ : Role} {x : Route} (h : J ρ x) : ∃ a, x.bgp = some a := by
  cases ρ <;> (obtain ⟨a, ha, _⟩ := h; exact ⟨a, ha⟩)

theorem J_gen {ρ : Role} {x : Route} (h : J ρ x) : x.generated = false := by
  cases ρ <;> (obtain ⟨a, ha, hg, _⟩ := h; exact hg)

theorem I_gen {ρ : Role} {x : Route} (h : I ρ x) : x.generated = false := by
  cases ρ
  · exact h.1
  all_goals (simp only [I] at h; exact J_gen h)

theorem J_I {ρ : Role} {x : Route} (h : J ρ x) : I ρ x := by
  cases ρ
  · obtain ⟨a, ha, hg, h1, h2, h3, h4⟩ := h
    refine ⟨hg, fun a' ha' => ?_⟩
    rw [ha] at ha'
    cases ha'
    exact ⟨h1, h2, h3, h4⟩
  all_goals (simp only [I]; exact h)

theorem I_J {ρ : Role} {x : Route} (h : I ρ x) {a : BgpAttrs} (ha : x.bgp = some a) : J ρ x := by
  cases ρ
  · exact ⟨a, ha, h.1, h.2 a ha⟩
  all_goals (simp only [I] at h; exact h)

/-- A route of an interface without BGP attributes is `edge0_0`'s. -/
theorem I_none {n : Nat} {x : Route} (h : I (roleOf n) x) (hb : x.bgp = none) : n = 12 := by
  cases hr : roleOf n
  · exact roleOf_e00 hr
  all_goals (rw [hr] at h; simp only [I] at h; obtain ⟨a, ha⟩ := J_bgp h; rw [hb] at ha; cases ha)

theorem getElem!_eq (v : Fin network.size) : network.routers[v.val]! = network.routers[v] :=
  getElem!_pos network.routers v.val v.isLt

theorem getElem!_of_some {i : Nat} {k : Router} (hk : network.routers[i]? = some k) :
    network.routers[i]! = k := by
  simp [getElem!_def, hk]

/-! ## The links of the table -/

theorem mem_links_keep (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) :
    { sender := l.sender, receiver := v.val, session := l.session,
      label := .keep (roleOf l.sender) (roleOf v.val) } ∈ table.links := by
  simp only [table, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, size20 v, ?_⟩
  simp only [linksOf, List.mem_append, List.mem_map, Array.mem_toList_iff, getElem!_eq]
  exact Or.inl (Or.inl ⟨l, hl, rfl⟩)

theorem mem_links_main (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (he : roleOf l.sender = .e00) :
    { sender := l.sender, receiver := v.val, session := l.session, main := true,
      label := .keepMain (roleOf l.sender) (roleOf v.val) } ∈ table.links := by
  simp only [table, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, size20 v, ?_⟩
  simp only [linksOf, List.mem_append, List.mem_filterMap, Array.mem_toList_iff, getElem!_eq]
  exact Or.inl (Or.inr ⟨l, hl, by simp [he]⟩)

theorem mem_links_deliver (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hd : delivers (roleOf l.sender) (roleOf v.val) = true) :
    { sender := l.sender, receiver := v.val, session := l.session,
      label := .deliver (roleOf l.sender) (roleOf v.val) } ∈ table.links := by
  simp only [table, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, size20 v, ?_⟩
  simp only [linksOf, List.mem_append, List.mem_filterMap, Array.mem_toList_iff, getElem!_eq]
  exact Or.inr ⟨l, hl, by simp [hd]⟩

theorem net_of_blk {x : Route} (h : InBlock blk x) : ∀ p, table.net = some p → x.network = p := by
  intro p hp
  simp only [table, Option.some.injEq] at hp
  subst hp
  simpa [InBlock, blk] using h

/-- What a neighbor sends of its interface, imported, is in the receiver's BGP interface. -/
theorem send_ok (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks, ∀ k,
    network.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock blk x →
    SendFitsP blk (J (roleOf v.val)) k l.session.reverse network.routers[v].config l.session x := by
  intro l hl k hk x hx hin
  have hcu : k.config = table.cfg l.sender := by simp [table, getElem!_of_some hk]
  have hcv : network.routers[v].config = table.cfg v.val := by simp [table, getElem!_eq]
  rw [hcv]
  refine sendFitsP_of_main hcu ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact links_vc _ (mem_links_keep v hl) x (net_of_blk hin) (I_J hx hb)
  · intro hnb
    have hg := I_gen hx
    refine ⟨hg, ?_⟩
    have he : roleOf l.sender = .e00 := by
      cases hr : roleOf l.sender
      · rfl
      all_goals
        exfalso
        have hx' : I (roleOf l.sender) x := hx
        rw [hr] at hx'
        simp only [I] at hx'
        obtain ⟨a, ha⟩ := J_bgp hx'
        simp [Route.isBgpRoute, ha, hg] at hnb
    exact links_vc _ (mem_links_main v hl he) x (net_of_blk hin) hx

/-- Redistribution gives routes of the router's BGP interface. -/
theorem origination_ok (v : Fin network.size) : ∀ p, network.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[v].config p →
    ∀ pol, name.bind network.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, P v.val x → InBlock blk x →
    FitsOptP blk (J (roleOf v.val)) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hin
  cases hb : x.bgp with
  | some a =>
    rw [redistribute_bgp (by simp [Route.isBgpRoute, hb, I_gen hx])]
    intro y hy; cases hy
  | none =>
    have h12 := I_none hx hb
    have h12lt : 12 < network.size := by rw [size_eq]; decide
    have hrv : network.routers[v] = network.routers[12]! := by
      rw [getElem!_pos network.routers 12 h12lt]
      simp only [Fin.getElem_fin, h12]
    rw [hrv] at hp hpol hnm ⊢
    rw [h12]
    have ho := origination12
    simp only [hp, decide_eq_true_eq] at ho
    rw [ho] at hnm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc := config12
      simp only [Option.bind_some] at hpol
      rw [hc] at hpol ⊢
      refine fitsOptP_of_triple ?_
      exact redist_keep p pol hpol x (net_of_blk hin dstP rfl) hb (I_gen hx)
    · simp at hpol

/-- The conditions of `step_blockP` on router `v`. -/
theorem blockRouter (v : Fin network.size) :
    BlockRouterP network blk P (fun _ _ _ => False) network.routers[v] := by
  have f := rf v
  obtain ⟨p, hp, hagg, -⟩ := f.bgp
  refine {
    base := ?_, statics := by rw [f.statics]; simp, generated := by rw [f.gens]; simp,
    ospfLocal := by rw [f.ospfLocal]; simp, isisLocal1 := by rw [f.isisLocal1]; simp,
    isisLocal2 := by rw [f.isisLocal2]; simp, ospfOwn := by unfold OspfOwnP; rw [f.ospf]; trivial,
    isisOwn := by unfold IsisOwnP; rw [f.isis]; trivial, bgp := ?_ }
  · intro y hy hin
    obtain ⟨h12, hb, hg, -⟩ := f.baseBlk y hy hin
    rw [f.index, P, h12]
    exact ⟨hg, fun a ha => by rw [hb] at ha; cases ha⟩
  · refine {
      announcements := by rw [f.anns]; simp, aggregates := ?_, origination := ?_, external := ?_,
      addPaths := ?_, generated := ?_, send := ?_ }
    · intro p' hp'
      rw [hp] at hp'; cases hp'
      simp [hagg]
    · intro p' hp' name mech hnm pol hpol x hx hin y hy hyin
      rw [f.index] at hx ⊢
      exact J_I (origination_ok v p' hp' name mech hnm pol hpol x hx hin y hy hyin)
    · intro ip s h; rw [f.ext] at h; simp at h
    · intro l hl k _; exact (f.links l hl).1
    · intro l hl k _; simp [(f.links l hl).2.1]
    · intro l hl k hk x hx hin
      rw [f.index]
      exact (send_ok v l hl k hk x hx hin).mono fun z hz => J_I hz

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (n : Nat) :
    KeepsBlockP blk (P n) (network.states Y n) := by
  unfold Network.states
  split
  · exact hY ⟨n, ‹_›⟩
  · exact keepsBlockP_empty

/-- An update of router `v` that succeeds keeps the invariant. -/
theorem step_inv {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (h : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) : Inv v st := by
  have f := rf v
  have := step_blockP (M := fun _ _ _ => False) h (blockRouter v)
    (by rw [f.index]; exact states_inv hY v.val) (by simp [hx])
    (fun l _ => states_inv hY l.sender) (fun l _ => states_inv hY l.sender)
    (fun l _ => states_inv hY l.sender)
  rw [f.index] at this
  exact this

/-- Updates do not fail. -/
theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) {x : Input}
    (hx : x = #[]) : ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck v Y x (by simp [hx])

end FatTree.Guarded.K4.Proof
