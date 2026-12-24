import experiments.fattree.runs.trial.Invariant
import experiments.fattree.runs.trial.Live

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-! ## Main RIBs -/

/-- A routing route of the least possible preference key: nothing beats it. -/
def Minimal (c : Route) : Bool := !c.nonRouting && c.admin == 0 && c.metric == 0

theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hm : Minimal c = true) :
    c ∈ mainRib rs := by
  simp only [Minimal, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  unfold mainRib bestBy
  apply mem_dedup_of_mem
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [h1]⟩, ?_⟩
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, h2, h3]

/-- The router's state comes from an update: its main RIB holds the best of routes that
include its base routes. -/
def Boot (r : Router) (x : RouterState) : Prop := ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ r.base, c ∈ rs

def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c => Minimal c && !c.nonForwarding && c.network == Prefix.make nh c.network.len
  | _ => true

theorem resolved_of {r : Router} {old : RouterState} {z : Route} (hb : Boot r old)
    (h : resolvesB r z = true) : resolvedIn (Rib.ofRoutes old.main) z = true := by
  unfold resolvedIn
  unfold resolvesB at h
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨j, hj, ⟨hmin, hnf⟩, hnet⟩ := h
    obtain ⟨rs, hm, hrs⟩ := hb
    have hc := mem_mainRib_min (hrs _ (Array.getElem_mem hj)) hmin
    rw [hm, resolvable_mainRib hc hnf (r.base[j].network.len.isLt) hnet]
    simp
  · rfl

/-! ## Selecting a route for the destination -/

def Has (x : RouterState) : Prop :=
  ∃ y ∈ x.bgpBest, y.network = FatTree.dst ∧ y.admin ≠ 0 ∧
    ((Rib.ofRoutes x.main).isActive y = true ∨ y.bgp.map (·.receivedFrom) = some .self)

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hexp : k.config.exportBgpFromBgpRib = true)
    {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)
    {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hkeep : (s.advertiseInactive || (k.config.exportBgpFromBgpRib &&
      (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true := by
    rcases hact with h | h
    · simp [h]
    · simp [h, hexp]
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hkeep, if_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

section
variable {N : Network} (U : Nat → Array Route)

theorem states_eq {Y : Fin N.size → RouterState} {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states
  rw [dite_eq_left_of_eq_true (eq_true hk)]

def linkB (N : Network) (U : Nat → Array Route) (k i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r => match N.routers[k]? with
    | none => false
    | some kr => kr.bgp.isSome && kr.config.exportBgpFromBgpRib &&
      match r.bgpLinks.find? (·.sender == k) with
      | none => false
      | some l => !l.session.reverse.additionalPaths && (U k).all fun u => u.network != FatTree.dst || u.admin == 0 ||
          match Bgp.exportRoute kr.config l.session.reverse u with
          | .ok (some e) => match Bgp.importRoute r.config l.session e with
            | .ok (some z) => resolvesB r z && z.network == FatTree.dst
            | _ => false
          | _ => false

theorem mem_U_of_keeps {u : Array Route} {x : RouterState} (hk : KeepsBlock blk u x) {y : Route}
    (hy : y ∈ x.bgpBest) (hd : y.network = FatTree.dst) : y ∈ u :=
  hk.1 y (by simp [hy]) (by show blk y.network = true; simp [blk, hd])

theorem cand_of_link {k i : Nat} (hl : linkB N U k i = true) (hk : k < N.size) (hi : i < N.size)
    {p : BgpProcess} (hp : N.routers[i].bgp = some p) {Y : Fin N.size → RouterState}
    {old : RouterState} {input : Input} {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers p (N.states Y) old (Rib.ofRoutes old.main) input = .ok cands)
    (hboot : Boot N.routers[i] old) (hkeep : KeepsBlock blk (U k) (Y ⟨k, hk⟩))
    (hhas : Has (Y ⟨k, hk⟩)) : ∃ c ∈ cands, c.network = FatTree.dst := by
  unfold linkB at hl
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hk] at hl
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hl
  obtain ⟨⟨⟨pk, hpk⟩, hexp⟩, hl⟩ := hl
  split at hl
  · cases hl
  · rename_i l hfind
    have hlm := Array.mem_of_find?_eq_some hfind
    have hls : l.sender = k := by simpa using Array.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hl
    obtain ⟨hap, hall⟩ := hl
    obtain ⟨y, hy, hyd, hya, hyk⟩ := hhas
    have hyU := mem_U_of_keeps hkeep hy hyd
    have hc := hall y hyU
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hyd, not_true_eq_false, false_or, beq_iff_eq, hya] at hc
    split at hc
    · rename_i e he
      split at hc
      · rename_i z hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hres, hzd⟩ := hc
        have hks : N.routers[l.sender]? = some N.routers[k] := by
          rw [hls, Array.getElem?_eq_getElem hk]
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports h hlm hks
        have hst : N.states Y l.sender = Y ⟨k, hk⟩ := by rw [hls]; exact states_eq hk
        rw [hst] at hxs
        have hex := exports_mem' hxs hpk hap hexp hy hyk he
        obtain ⟨c, hc, hck⟩ := (bgpCandidates_mem h).2 l hlm _ hks xs (by rw [hst]; exact hxs) e hex z hz
          (resolved_of hboot hres)
        refine ⟨c, hc, ?_⟩
        have : c.network = z.network := congrArg Prod.fst hck
        rw [this, hzd]
      · cases hc
    · cases hc

end

end FatTree.Open.K12.Sol
