import experiments.fattree.runs.trial.Update
import experiments.fattree.runs.trial.Fair
import experiments.fattree.runs.trial.StepOkX
import experiments.fattree.spec.Properties.Reach

/-!
# A certificate that every edge router eventually selects a route for a destination

For a destination `d`, a certificate is a block invariant `U` (the routes each router may hold
for `d`, checked by `blockRouterCheck`), an origin `o`, and a tree of links `par` along which a
route for `d` reaches every edge router, ranked by `rank`. `certB` checks it by computation;
`sound` proves that it implies the requirement, eventually forever, under every fair schedule.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy LeanBatfish.Theory

def dBlock (d : Prefix) : Prefix → Bool := fun n => n == d

def noMenu : Nat → Ip → Array Route := fun _ _ => #[]

/-- A route of `U` a router may select as best path for `d`. -/
def isG (d : Prefix) (g : Route) : Bool := g.network == d && g.protocol != .connected

/-- A best path the router exports whether or not it is active: its own. -/
def selfKeepB (r : Router) (g : Route) : Bool :=
  r.config.exportBgpFromBgpRib && g.bgp.map (·.receivedFrom) == some .self

/-- Whatever best path for `d` router `k` selects, it exports it. -/
def keepModeB (d : Prefix) (U : Nat → Array Route) (k : Router) : Bool :=
  (U k.index).all (fun g => !isG d g || selfKeepB k g) ||
  (k.base.all (fun b => b.network != d) && (U k.index).all (fun g => !isG d g || !g.nonRouting))

/-- Over link `j` of router `r`, every route the sender may select for `d` reaches `r`. -/
def edgeB (N : Network) (d : Prefix) (U : Nat → Array Route) (r : Router) (j : Nat) : Bool :=
  match r.bgpLinks[j]? with
  | none => false
  | some l => match N.routers[l.sender]? with
    | none => false
    | some k => keepModeB d U k && (U l.sender).all fun g => !isG d g ||
        (match Bgp.exportRoute k.config l.session.reverse g with
         | .ok (some e) => match Bgp.importRoute r.config l.session e with
            | .ok (some z) => z.network == d &&
                (match z.nextHop with | .ip nh => nh == l.session.remoteIp | _ => true)
            | _ => false
         | _ => false)

/-- Router `r`, with process `p`, originates a route for `d` from main-RIB route `u`. -/
def originatesB (r : Router) (p : BgpProcess) (d : Prefix) (u : Route) : Bool :=
  (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech u with
      | .ok (some g) => g.network == d
      | _ => false
    | none => false

def originB (N : Network) (d : Prefix) (U : Nat → Array Route) (o : Nat) : Bool :=
  match N.routers[o]? with
  | some r => match r.bgp with
    | some p => r.base.any (fun b => b.network == d && !b.nonRouting) &&
      (U o).all (fun u => u.network != d || u.nonRouting || originatesB r p d u) &&
      (U o).all (fun g => !isG d g || selfKeepB r g)
    | none => false
  | none => false

def isEdgeB (r : Router) : Bool := FatTree.tier r.config.hostname == some 0

/-- The global checks. -/
def globalB (N : Network) : Bool :=
  LeanBatfish.Policy.Ext.S.Model.stepCheckX N && (List.range N.size).all fun i => routerOkG i N.routers[i]! &&
    N.routers[i]!.bgpLinks.all fun l => !l.session.reverse.additionalPaths

/-- The checks of a certificate for destination `d`. -/
def certB (N : Network) (d : Prefix) (U : Nat → Array Route) (par : Nat → Option Nat)
    (rank : Nat → Nat) (o : Nat) : Bool :=
  (N.routers.all fun r => N.blockRouterCheck (dBlock d) U noMenu r) &&
  originB N d U o &&
  (List.range N.size).all fun i =>
    (match par i with
     | none => true
     | some j => edgeB N d U N.routers[i]! j && (match N.routers[i]!.bgpLinks[j]? with
         | some l => decide (rank l.sender < rank i) && (l.sender == o || (par l.sender).isSome)
         | none => false)) &&
    (!(isEdgeB N.routers[i]!) || i == o || (par i).isSome)

/-! ## Predicates on router states -/

def keepOK (r : Router) (x : RouterState) (g : Route) : Prop :=
  (Rib.ofRoutes x.main).isActive g = true ∨
    (r.config.exportBgpFromBgpRib = true ∧ g.bgp.map (·.receivedFrom) = some .self)

/-- Router `r` with block `Ui` selects a route for `d` that it exports. -/
def Good (d : Prefix) (Ui : Array Route) (r : Router) (x : RouterState) : Prop :=
  ∃ g ∈ x.bgpBest, g.network = d ∧ g ∈ Ui ∧ g.protocol ≠ .connected ∧ keepOK r x g

def ConnOK (r : Router) (x : RouterState) : Prop :=
  ∀ l ∈ r.bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

def MainD (r : Router) (p : BgpProcess) (d : Prefix) (x : RouterState) : Prop :=
  ∃ u ∈ x.main, originatesB r p d u = true

/-! ## One update -/

section
variable {net : Array Router} {r : Router} {i : Nat} {X : Nat → RouterState} {st : RouterState}
  {d : Prefix} {U : Nat → Array Route}

/-- An update that has a best path for `d` selects one it exports. -/
theorem good_after (hg : RouterG i r) (h : r.step net X #[] = .ok st)
    (hmode : keepModeB d U r = true) (hblock : KeepsBlock (dBlock d) (U i) st)
    (hb : ∃ b ∈ st.bgpBest, b.network = d) : Good d (U i) r st := by
  obtain ⟨p, cands, hp, hagg, hc, hbest, hmain⟩ := step_shape hg h
  have hnc : ∀ x ∈ st.bgpBest, x.protocol ≠ .connected := fun x hx =>
    cands_not_connected hc hg.ann hagg x (mem_selectBgp (Or.inr (hbest ▸ hx)))
  have hU : ∀ x ∈ st.bgpBest, x.network = d → x ∈ U i := fun x hx hxd =>
    hblock.1 x (by simp [hx]) (by simp [InBlock, dBlock, hxd])
  obtain ⟨b, hb, hbd⟩ := hb
  have hidx : r.index = i := hg.index
  unfold keepModeB at hmode
  rw [hidx] at hmode
  simp only [Bool.or_eq_true, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true',
    bne_iff_ne, ne_eq] at hmode
  have hisG : ∀ x ∈ st.bgpBest, x.network = d → isG d x = true := fun x hx hxd => by
    simp [isG, hxd, hnc x hx]
  rcases hmode with hself | ⟨hbase, hnr⟩
  · refine ⟨b, hb, hbd, hU b hb hbd, hnc b hb, Or.inr ?_⟩
    rcases hself b (hU b hb hbd) with h1 | h1
    · rw [hisG b hb hbd] at h1; cases h1
    · simp only [selfKeepB, Bool.and_eq_true, beq_iff_eq] at h1; exact h1
  · have hbnr : b.nonRouting = false := by
      rcases hnr b (hU b hb hbd) with h1 | h1
      · rw [hisG b hb hbd] at h1; cases h1
      · exact h1
    obtain ⟨y, hy, hyd⟩ := mainRib_nonempty (rs := r.base ++ st.bgpBest.filter (!·.nonRouting))
      (p := d) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbd, hbnr⟩
    have hyb : y ∈ st.bgpBest := by
      rcases Array.mem_append.mp (mem_mainRib hy) with h1 | h1
      · exact absurd hyd (hbase y h1)
      · exact (Array.mem_filter.mp h1).1
    refine ⟨y, hyb, hyd, hU y hyb hyd, hnc y hyb, Or.inl ?_⟩
    rw [hmain]
    exact isActive_mainRib hy

/-- The origin's main RIB, after an update, has the route it originates `d` from. -/
theorem mainD_after (hg : RouterG i r) (h : r.step net X #[] = .ok st) {p : BgpProcess}
    (hp : r.bgp = some p)
    (hbase : r.base.any (fun b => b.network == d && !b.nonRouting) = true)
    (horig : (U i).all (fun u => u.network != d || u.nonRouting || originatesB r p d u) = true)
    (hblock : KeepsBlock (dBlock d) (U i) st) : MainD r p d st := by
  obtain ⟨p', cands, hp', hagg, hc, hbest, hmain⟩ := step_shape hg h
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbase
  obtain ⟨b, hbm, hbd, hbnr⟩ := hbase
  obtain ⟨y, hy, hyd⟩ := mainRib_nonempty (rs := r.base ++ st.bgpBest.filter (!·.nonRouting))
    (p := d) ⟨b, Array.mem_append_left _ hbm, hbd, hbnr⟩
  have hynr : y.nonRouting = false := by
    have := (Array.mem_filter.mp (mem_bestBy hy)).2
    simpa using this
  have hyU : y ∈ U i := hblock.1 y (by rw [hmain]; simp [hy]) (by simp [InBlock, dBlock, hyd])
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at horig
  refine ⟨y, by rw [hmain]; exact hy, ?_⟩
  rcases horig y hyU with (h1 | h1) | h1
  · exact absurd hyd h1
  · rw [hynr] at h1; cases h1
  · exact h1

/-- A router receives a route for `d` over a link of the tree. -/
theorem best_from_parent (hg : RouterG i r) (h : r.step net X #[] = .ok st) {j : Nat}
    {l : BgpLink} (hl : r.bgpLinks[j]? = some l) {k : Router} (hk : net[l.sender]? = some k)
    (hgk : RouterG l.sender k) (hap : l.session.reverse.additionalPaths = false)
    (hall : (U l.sender).all (fun g => !isG d g ||
        (match Bgp.exportRoute k.config l.session.reverse g with
         | .ok (some e) => match Bgp.importRoute r.config l.session e with
            | .ok (some z) => z.network == d &&
                (match z.nextHop with | .ip nh => nh == l.session.remoteIp | _ => true)
            | _ => false
         | _ => false)) = true)
    (hgood : Good d (U l.sender) k (X l.sender)) (hconn : ConnOK r (X r.index)) :
    ∃ b ∈ st.bgpBest, b.network = d := by
  obtain ⟨p, cands, hp, hagg, hc, hbest, hmain⟩ := step_shape hg h
  have hlm : l ∈ r.bgpLinks := by
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hl
    exact Array.getElem_mem hj
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hlm hk
  obtain ⟨g, hgb, hgd, hgU, hgc, hkeep⟩ := hgood
  have hG : isG d g = true := by simp [isG, hgd, hgc]
  have hg' := (Array.all_eq_true'.mp hall) g hgU
  rw [hG] at hg'
  simp only [Bool.not_true, Bool.false_or] at hg'
  obtain ⟨pk, hpk, _, _⟩ := hgk.bgp
  split at hg'
  · rename_i e he
    split at hg'
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at hg'
      obtain ⟨hzd, hnh⟩ := hg'
      have hem := exports_mem' hxs hpk hap hgb hkeep he
      have hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true := by
        unfold resolvedIn
        split
        · rename_i nh hnh'
          rw [hnh'] at hnh
          simp only [beq_iff_eq] at hnh
          subst hnh
          simp [hconn l hlm]
        · rfl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hlm k hk xs hxs e hem z hz hres
      obtain ⟨b, hb, hbn⟩ := best_of_cand (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy
      refine ⟨b, hbest ▸ hb, ?_⟩
      rw [hbn, ← hzd]
      exact congrArg Prod.fst hyk
    · cases hg'
  · cases hg'

/-- The origin selects the route it originates for `d`. -/
theorem best_at_origin (hg : RouterG i r) (h : r.step net X #[] = .ok st) {p : BgpProcess}
    (hp : r.bgp = some p) (hmd : MainD r p d (X r.index)) :
    ∃ b ∈ st.bgpBest, b.network = d := by
  obtain ⟨p', cands, hp', hagg, hc, hbest, hmain⟩ := step_shape hg h
  rw [hp] at hp'; cases hp'
  obtain ⟨u, hu, ho⟩ := hmd
  unfold originatesB at ho
  simp only [List.any_eq_true] at ho
  obtain ⟨⟨name, mech⟩, hnm, ho⟩ := ho
  split at ho
  · rename_i pol hpol
    split at ho
    · rename_i g hgr
      simp only [beq_iff_eq] at ho
      obtain ⟨c, hc', hcn⟩ := cands_of_originated hc hnm hpol hu hgr
      obtain ⟨b, hb, hbn⟩ := best_of_cand (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hc'
      exact ⟨b, hbest ▸ hb, by rw [hbn, hcn, ho]⟩
    · cases ho
  · cases ho

end

end Trial
