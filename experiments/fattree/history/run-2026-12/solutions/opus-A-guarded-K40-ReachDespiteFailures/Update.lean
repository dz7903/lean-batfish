import experiments.fattree.runs.trial.Closure
import experiments.fattree.runs.trial.Lemmas

/-!
# One update of a router of the fat tree

The computed checks (`routerB`, `originB`, `goodLink`) and what they give about one update:
the invariant `Inv` is kept (`inv_update`), the main RIB keeps the base routes (`pm_update`),
the origin selects a route for the destination (`has_origin`), and so does a router that reads
a neighbor that selects one over a good link (`has_link`).
-/

namespace FatTree.Guarded.K40.Trial

attribute [local irreducible] network

set_option maxRecDepth 200000

/-- Router `i`. -/
abbrev R (i : Fin network.size) : LeanBatfish.Model.Router := network.routers[i.val]'i.isLt

open LeanBatfish LeanBatfish.Model Reasoning

def U (i : Nat) : Array Route := table[i]!

def menu : Nat → Ip → Array Route := fun _ _ => #[]

def selfB (k : Router) (r : Route) : Bool :=
  k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self

/-- The main-RIB preference of the routing routes for the destination a router may hold. -/
def K (i : Nat) : Nat × Nat :=
  (((U i).find? fun y => blk y.network && !y.nonRouting).map Rib.mainPreference).getD (0, 0)

/-- The checks on router `i`. -/
def routerB (i : Fin network.size) : Bool :=
  let r := R i
  r.index == i.val &&
  (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
  r.bgpLinks.all (fun l => l.sender != i.val) &&
  network.blockRouterCheck blk U menu r &&
  (U i).all (fun y => !blk y.network || y.nonRouting || Rib.mainPreference y == K i) &&
  (U i).all (fun y => !blk y.network || selfB r y || !y.nonRouting) &&
  r.announcements.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false)

/-- A route offered with next hop `z.nextHop` resolves through a connected route of `r`. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c => !c.nonRouting && !c.nonForwarding &&
      Rib.mainPreference c == (0, 0) && c.network == Prefix.make nh c.network.len
  | _ => true

def linkOk (k r : Router) (l : BgpLink) (x : Route) : Bool :=
  match okSome (Bgp.exportRoute k.config l.session.reverse x) with
  | some e => match okSome (Bgp.importRoute r.config l.session e) with
    | some z => resolvesB r z
    | none => false
  | none => false

/-- Every route for the destination router `u` may select reaches `v`. -/
def goodLink (u v : Fin network.size) : Bool :=
  (R v).bgpLinks.any fun l => l.sender == u.val && !l.session.reverse.additionalPaths &&
    (U u).all fun x => !blk x.network || !bgpProto x || linkOk (R u) (R v) l x

/-- The origin redistributes a connected route for the destination. -/
def originB (i : Fin network.size) : Bool :=
  let r := R i
  match r.bgp with
  | some p => r.base.any fun c => blk c.network && !c.nonRouting &&
      Rib.mainPreference c == (0, 0) && (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (okSome (Bgp.redistribute r.config p pol mech c)).isSome
        | none => false
  | none => false

/-! ## States -/

/-- The invariant of every router. -/
def Inv (i : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U i) x ∧ (∀ r ∈ x.bgpBest, blk r.network = true → keepB (R i) x r) ∧
    ∀ r ∈ x.bgpBest, bgpProto r = true

/-- The main RIB was computed from routes that include the router's base routes. -/
def Pm (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ L, x.main = mainRib L ∧ ∀ c ∈ (R i).base, c ∈ L

/-- The router selects a route for the destination. -/
def Has (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, blk r.network = true

theorem inv_init (i : Fin network.size) : Inv i (network.init i) :=
  ⟨keepsBlock_empty, fun r hr => by simp [Network.init] at hr, fun r hr => by simp [Network.init] at hr⟩

theorem okSome_eq {e : EvalM (Option Route)} {y : Route} (h : okSome e = some y) :
    e = .ok (some y) := by
  unfold okSome at h
  split at h <;> simp_all

theorem states_fin (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_nat (Y : Fin network.size → RouterState) {j : Nat} (h : j < network.size) :
    network.states Y j = Y ⟨j, h⟩ := by
  simp [Network.states, h]

theorem keeps_states {Y : Fin network.size → RouterState} (hY : ∀ k, Inv k (Y k)) (j : Nat) :
    KeepsBlock blk (U j) (network.states Y j) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

theorem mainRib_nonRouting {L : Array Route} {y : Route} (h : y ∈ mainRib L) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup h)).1
  simpa using (Array.mem_filter.mp this).2

section
variable (hstep : network.stepCheck = true)
include hstep

theorem update_step (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, (R i).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network hstep i Y #[] (by simp)

theorem inv_update (i : Fin network.size) (hc : routerB i = true)
    {Y : Fin network.size → RouterState} (hY : ∀ k, Inv k (Y k)) :
    Inv i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step hstep i Y
  rw [heq]
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hidx, hmp⟩, _⟩, hblock⟩, hkey⟩, hself⟩, hann⟩, hagg⟩ := hc
  have hkeeps : KeepsBlock blk (U i) st := by
    have := step_block (U := U) (menu := menu) hst hblock
      (by rw [hidx]; exact keeps_states hY _) (by simp)
      (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
    rwa [hidx] at this
  have hproto : ∀ r ∈ st.bgpBest, bgpProto r = true := by
    intro r hr
    have hp : ∃ p, (R i).bgp = some p ∧ p.aggregates = #[] := by
      revert hagg; split
      · rename_i p hp; intro h; exact ⟨p, hp, by simpa using h⟩
      · intro h; cases h
    obtain ⟨p, hp, hagg'⟩ := hp
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
    have hres2 := congrArg Prod.snd hres
    simp only at hres2
    rw [hres2] at hr
    exact bgpCandidates_proto hcands (by simpa using hann) hagg' r (mem_selectBgp (Or.inr hr))
  refine ⟨hkeeps, ?_, hproto⟩
  intro r hr hblk
  have hrU : r ∈ U i := (Every.ofKeeps hkeeps).2.2.1 r hr hblk
  have h3 := hself r hrU
  by_cases hs : selfB (R i) r = true
  · unfold keepB; unfold selfB at hs; simp [hs]
  · have h : r.nonRouting = false := by
      rcases h3 with (h | h) | h
      · rw [hblk] at h; exact absurd h (by decide)
      · exact absurd h hs
      · exact h
    have hp : ∃ p, (R i).bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
      revert hmp; split
      · rename_i p hp; intro h; exact ⟨p, hp, by simpa using h⟩
      · intro h; cases h
    obtain ⟨p, hp, hmul⟩ := hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    unfold keepB
    simp only [Bool.or_eq_true]
    right
    rw [hmain]
    apply isActive_mainRib
    apply mem_mainRib_of_kept _ h
    · intro y hy hyn
      have hyst : y ∈ st.main := by rw [hmain]; exact hy
      have hyb : blk y.network = true := by rw [hyn]; exact hblk
      have hyU : y ∈ U i := (Every.ofKeeps hkeeps).1 y hyst hyb
      have hynr := mainRib_nonRouting hy
      have h1 : Rib.mainPreference y = K i := by
        have := hkey y hyU; simpa [hyb, hynr] using this
      have h2 : Rib.mainPreference r = K i := by
        have := hkey r hrU; simpa [hblk, h] using this
      rw [h1, h2]
      simp [Rib.morePreferred]
    · refine Array.mem_append_right _ (Array.mem_filter.mpr ⟨?_, by simp [h]⟩)
      simp only [hp, exposed, hmul, Bool.not_false, ite_true]
      exact hr

theorem pm_update (i : Fin network.size) (Y : Fin network.size → RouterState) :
    Pm i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step hstep i Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

/-- The BGP part of an update. -/
theorem update_bgp (i : Fin network.size) (hidx : (R i).index = i.val) {p : BgpProcess}
    (hp : (R i).bgp = some p) (Y : Fin network.size → RouterState) :
    ∃ cands, (R i).bgpCandidates network.routers p (network.states Y) (Y i)
        (Rib.ofRoutes (Y i).main) #[] = .ok cands ∧
      (network.system.update i Y #[]).bgpBest =
        (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
  obtain ⟨st, hst, heq⟩ := update_step hstep i Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hidx, states_fin] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, congrArg Prod.snd hres⟩

theorem has_origin (o : Fin network.size) (hidx : (R o).index = o.val) (hc : originB o = true)
    {Y : Fin network.size → RouterState} (hpm : Pm o (Y o)) :
    Has (network.system.update o Y #[]) := by
  dsimp only [originB] at hc
  generalize hp : (R o).bgp = ob at hc
  cases ob with
  | none => cases hc
  | some p =>
  simp only [] at hc
  obtain ⟨c, hcb, hc⟩ := Array.any_eq_true'.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨hblk, hnr⟩, hkey⟩, hc⟩ := hc
  obtain ⟨⟨name, mech⟩, hnm, hc⟩ := List.any_eq_true.mp hc
  generalize hpol : name.bind (R o).config.routingPolicies.find? = opol at hc
  cases opol with
  | none => cases hc
  | some pol =>
  simp only [] at hc
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc
  have hy := okSome_eq hy
  obtain ⟨L, hL, hbase⟩ := hpm
  have hcm : c ∈ (Y o).main := by rw [hL]; exact mem_mainRib_of_zero (hbase c hcb) hnr hkey
  obtain ⟨cands, hcands, hbest⟩ := update_bgp hstep o hidx hp Y
  obtain ⟨y', hy', hn'⟩ := bgpCandidates_orig hcands hnm hpol hcm hy
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hy'
  refine ⟨b, by rw [hbest]; exact hb, ?_⟩
  rw [hbn, hn', redistribute_network hy]
  exact hblk

theorem has_link (u v : Fin network.size) (hidx : (R v).index = v.val)
    (hpv : ∃ p, (R v).bgp = some p) (hpu : ∃ p, (R u).bgp = some p)
    (hg : goodLink u v = true) {Y : Fin network.size → RouterState} (hY : ∀ k, Inv k (Y k))
    (hu : Has (Y u)) (hpm : Pm v (Y v)) :
    Has (network.system.update v Y #[]) := by
  obtain ⟨p, hp⟩ := hpv
  obtain ⟨pu, hpu⟩ := hpu
  unfold goodLink at hg
  obtain ⟨l, hl, hg⟩ := Array.any_eq_true'.mp hg
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.all_eq_true',
    Bool.or_eq_true] at hg
  obtain ⟨⟨hsender, hap⟩, hall⟩ := hg
  obtain ⟨r, hr, hrb⟩ := hu
  have hrU : r ∈ U u := (Every.ofKeeps (hY u).1).2.2.1 r hr hrb
  have hkeep := (hY u).2.1 r hr hrb
  have hpr := (hY u).2.2 r hr
  have hok : linkOk (R u) (R v) l r = true := by
    rcases hall r hrU with (h | h) | h
    · rw [hrb] at h; cases h
    · rw [hpr] at h; cases h
    · exact h
  unfold linkOk at hok
  generalize hoe : okSome (Bgp.exportRoute (R u).config l.session.reverse r) = oe at hok
  cases oe with
  | none => cases hok
  | some e =>
  simp only [] at hok
  generalize hoz : okSome (Bgp.importRoute (R v).config l.session e) = oz at hok
  cases oz with
  | none => cases hok
  | some z =>
  simp only [] at hok
  have he := okSome_eq hoe
  have hz := okSome_eq hoz
  obtain ⟨cands, hcands, hbest⟩ := update_bgp hstep v hidx hp Y
  have hk : network.routers[l.sender]? = some (R u) := by
    rw [hsender]; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hsender]; exact states_fin Y u
  rw [hsu] at hxs
  have hexs := exports_mem_keep hxs hpu hap hr hkeep he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    unfold resolvesB at hok
    split
    · rename_i nh hnh
      rw [hnh] at hok
      simp only [] at hok
      obtain ⟨c, hcb, hc⟩ := Array.any_eq_true'.mp hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨hnr, hnf⟩, hkey⟩, hnet⟩ := hc
      obtain ⟨L, hL, hbase⟩ := hpm
      have hcm := mem_mainRib_of_zero (hbase c hcb) hnr hkey
      rw [hL, resolvable_mainRib hcm hnf c.network.len.isLt (ip := nh) (by simp only [Fin.eta]; exact hnet)]
      simp
    all_goals rfl
  have hsrc := (bgpCandidates_mem hcands).2 l hl (R u) hk xs (by rw [hsu]; exact hxs) e hexs z hz hres
  obtain ⟨y, hy, hyk⟩ := hsrc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  refine ⟨b, by rw [hbest]; exact hb, ?_⟩
  have hyz := congrArg Prod.fst hyk
  simp only [sourceKey] at hyz
  rw [hbn, hyz, (importRoute_network hz).1, (exportRoute_network he).1]
  exact hrb

end

end FatTree.Guarded.K40.Trial
