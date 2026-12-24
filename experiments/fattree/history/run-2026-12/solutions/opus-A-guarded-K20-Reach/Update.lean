import experiments.fattree.runs.trial.Routes
import experiments.fattree.runs.trial.Checks

/-!
# What one update establishes

For a router `r` of network `N`, from the states `X` it reads:

* `conn_step`: its main RIB holds its own routes of distance and metric 0, so the next hops on
  its links resolve (`Conn`);
* `has_step`: it selects a route for the destination that it keeps for export (`Has`), when a
  neighbor over a good link does;
* `has_step_origin`: the router that originates the destination does, when it held its own
  route before.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- The router selects a route for the destination and keeps it for export; the route is not
one of distance 0 offered to the main RIB (which no BGP RIB selects). -/
def Has (k : Router) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ keepsForExport k.config x.main r = true ∧
    ¬ (r.admin = 0 ∧ r.nonRouting = false)

/-- The router's main RIB holds its own routes of distance and metric 0, and the next hops
they cover resolve. -/
def Conn (r : Router) (x : RouterState) : Prop :=
  (∀ b ∈ r.base, zeroB b = true → b ∈ x.main) ∧
  (∀ nh, connB r nh = true → Bgp.resolvable (Rib.ofRoutes x.main) nh = true)

theorem zeroB_spec {b : Route} (h : zeroB b = true) :
    b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false := by
  simp only [zeroB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem conn_step {r : Router} {net : Array Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) : Conn r st := by
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hmem : ∀ b ∈ r.base, zeroB b = true → b ∈ st.main := by
    intro b hb hz
    obtain ⟨ha, hm, hnr⟩ := zeroB_spec hz
    rw [hmain]
    exact mem_mainRib_of_zero (by simp [Array.mem_append, hb]) hnr ha hm
  refine ⟨hmem, fun nh hnh => ?_⟩
  simp only [connB, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hnh
  obtain ⟨j, hj, ⟨⟨hz, hf⟩, hnet⟩⟩ := hnh
  have hb := hmem _ (Array.getElem_mem hj) hz
  rw [hmain] at hb ⊢
  exact resolvable_mainRib hb hf r.base[j].network.len.isLt hnet

/-- Routes for the destination. -/
theorem blk_iff {n : Prefix} : blk n = true ↔ n = FatTree.dst := by
  simp [blk]

/-- An update keeps the router's routes for the destination among its list. -/
theorem keeps_step {N : Network} {U : Nat → Array Route} {r : Router} {X : Nat → RouterState}
    {st : RouterState} (h : r.step N.routers X #[] = .ok st)
    (hc : N.blockRouterCheck blk U (fun _ _ => #[]) r = true)
    (hInv : ∀ n, KeepsBlock blk (U n) (X n)) : KeepsBlock blk (U r.index) st :=
  step_block h hc (hInv _) (fun a ha => by simp at ha) (fun l _ => hInv _) (fun l _ => hInv _)
    (fun l _ => hInv _)

/-- **A router selects a route for the destination when a neighbor over a good link does.** -/
theorem has_step {N : Network} {U : Nat → Array Route} {r : Router} {X : Nat → RouterState}
    {st : RouterState} (h : r.step N.routers X #[] = .ok st)
    (hc : N.blockRouterCheck blk U (fun _ _ => #[]) r = true)
    (hInv : ∀ n, KeepsBlock blk (U n) (X n))
    {p : BgpProcess} (hp : r.bgp = some p) (hmp : (Bgp.ribSettings p).multipath = false)
    (hbase : r.base.all (fun b => !blk b.network) = true)
    (hnr : (U r.index).all (fun x => !blk x.network || (!x.nonRouting && x.admin != 0)) = true)
    (hconn : Conn r (X r.index))
    {l : BgpLink} (hl : l ∈ r.bgpLinks) (hlink : linkB N U r l = true)
    (hhas : ∀ k, N.routers[l.sender]? = some k → Has k (X l.sender)) :
    Has r st := by
  -- The neighbor and its route.
  unfold linkB at hlink
  split at hlink
  · cases hlink
  rename_i k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hlink
  obtain ⟨⟨⟨pk, hpk⟩, hadd⟩, hall⟩ := hlink
  obtain ⟨x, hx, hxd, hkeep, hx0⟩ := hhas k hk
  have hxU : x ∈ U l.sender :=
    (Every.ofKeeps (hInv l.sender)).2.2.1 x hx (blk_iff.mpr hxd)
  have hxc := (Array.all_eq_true'.mp hall) x hxU
  have hx0' : (x.admin == 0 && !x.nonRouting) = false := by
    cases h1 : x.admin == 0 <;> cases h2 : x.nonRouting <;> simp_all
  simp only [blk_iff.mpr hxd, Bool.not_true, Bool.false_or] at hxc
  simp only [hx0', Bool.false_or] at hxc
  split at hxc
  case h_2 => cases hxc
  rename_i e he
  split at hxc
  case h_2 => cases hxc
  rename_i z hz
  have hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true := by
    unfold resolvedIn
    split at hxc
    · rename_i nh hnh
      rw [hnh]
      simp [hconn.2 nh hxc]
    · split <;> simp_all
  -- The update's BGP step.
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts h
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hexp := exports_mem' hxs hpk hadd hx hkeep he
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs e hexp z hz hres
  have hyd : y.network = FatTree.dst := by
    have h1 : y.network = z.network := congrArg Prod.fst hyz
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hxd]
  obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X r.index).main)
    (old := (X r.index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  -- The new state keeps its routes for the destination among its list.
  have hkeeps := keeps_step h hc hInv
  have hbU : b ∈ U r.index := (Every.ofKeeps hkeeps).2.2.1 b hb' (blk_iff.mpr (hbd.trans hyd))
  have hbnr : b.nonRouting = false := by
    have := (Array.all_eq_true'.mp hnr) b hbU
    simp only [blk_iff.mpr (hbd.trans hyd), Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true'] at this
    exact this.1
  -- The main RIB has a route for the destination, and it is a best path.
  obtain ⟨others, hothers, hmain'⟩ := step_main_block h hc hbase
    (by simpa using hInv r.index) (fun l _ => hInv _) (fun l _ => hInv _)
  have hexposed : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hp] at hmain'
  simp only [hexposed] at hmain'
  obtain ⟨y', hy', hy'd⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩), hbd, hbnr⟩
  have hy'best : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h' | h'
    · exact absurd (show blk y'.network = true by rw [hy'd, hyd]; simp [blk]) (hothers y' h')
    · exact (Array.mem_filter.mp h').1
  have hy'0 : ¬ (y'.admin = 0 ∧ y'.nonRouting = false) := by
    have hy'U : y' ∈ U r.index :=
      (Every.ofKeeps hkeeps).2.2.1 y' hy'best (blk_iff.mpr (hy'd.trans hyd))
    have := (Array.all_eq_true'.mp hnr) y' hy'U
    simp only [blk_iff.mpr (hy'd.trans hyd), Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true', bne_iff_ne] at this
    exact fun h' => this.2 h'.1
  refine ⟨y', hy'best, hy'd.trans hyd, ?_, hy'0⟩
  unfold keepsForExport
  rw [hmain', isActive_mainRib hy']
  simp

/-- **The origin selects a route for the destination**, once its main RIB holds its own route
for it. -/
theorem has_step_origin {N : Network} {U : Nat → Array Route} {r : Router}
    {X : Nat → RouterState} {st : RouterState} (h : r.step N.routers X #[] = .ok st)
    (hc : N.blockRouterCheck blk U (fun _ _ => #[]) r = true)
    (hInv : ∀ n, KeepsBlock blk (U n) (X n))
    (horig : originB r (U r.index) = true) (hconn : Conn r (X r.index)) : Has r st := by
  unfold originB at horig
  split at horig
  · cases horig
  rename_i p hp
  simp only [Bool.and_eq_true, Array.any_eq_true, List.any_eq_true, Array.isEmpty_iff,
    Array.all_eq_true', decide_eq_true_eq] at horig
  obtain ⟨⟨⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlinks⟩, j, hj, ⟨hblk, hz⟩, ⟨name, mech⟩, hm, hred⟩, hall⟩ :=
    horig
  split at hred
  case h_2 => cases hred
  rename_i pol hpol
  split at hred
  case h_2 => cases hred
  rename_i y hy
  have hc0 := hconn.1 _ (Array.getElem_mem hj) hz
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts h
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨y', hy', hy'n⟩ := bgpCandidates_originated hcands hm hpol hc0 hy
  have hyd : y'.network = FatTree.dst := by
    rw [hy'n, redistribute_network hy, ← blk_iff.mp hblk]
  obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hadm := bgpCandidates_admin hcands hka hann hagg (m := 1)
    (fun e he => by rw [hext] at he; simp at he) hlinks b hbc
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hkeeps := keeps_step h hc hInv
  have hbblk : blk b.network = true := blk_iff.mpr (hbd.trans hyd)
  have hbU : b ∈ U r.index := (Every.ofKeeps hkeeps).2.2.1 b hb' hbblk
  have hb0 : ¬ (b.admin = 0 ∧ b.nonRouting = false) := fun h' => by
    have := hadm h'.2; omega
  have hbc' := hall b hbU
  simp only [hbblk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hbc'
  refine ⟨b, hb', hbd.trans hyd, ?_, hb0⟩
  unfold keepsForExport
  rcases hbc' with hself | h0
  · simp [hself]
  · exact absurd h0 hb0

end Trial
