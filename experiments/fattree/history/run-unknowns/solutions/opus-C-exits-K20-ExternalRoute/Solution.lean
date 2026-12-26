import experiments.fattree.runs.trial.Inv

/-!
# `FatTree.Exits.K20.external_route`, by a CB-graph

See `NOTES.md`.
-/

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree.Exits.K20.Sol

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

/-- The tenant bits of one or two tenants are among `smallBits`. -/
theorem bitsOf_mem (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (h2 : S.length ≤ 2) : bitsOf S ∈ smallBits := by
  have h1 : ∀ a ∈ List.range 8, bitsOf [a + 1] ∈ smallBits := by decide
  have h2' : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8, bitsOf [a + 1, b + 1] ∈ smallBits := by
    decide
  match S, hS, hne, h2 with
  | [a], hS, _, _ =>
    have := hS a (by simp)
    have := h1 (a - 1) (List.mem_range.mpr (by omega))
    rwa [show a - 1 + 1 = a by omega] at this
  | [a, b], hS, _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    have := h2' (a - 1) (List.mem_range.mpr (by omega)) (b - 1) (List.mem_range.mpr (by omega))
    rwa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at this
  | _ :: _ :: _ :: _, _, _, h2 => simp at h2

theorem chainsCheck_ok : chainsCheckIn network = true := by native_decide

/-- Every target is connected to the CB-roots. -/
theorem connected_targets (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (h2 : S.length ≤ 2) :
    ∀ f ∈ targetsL, Connected rootsL (edgesL (bitsOf S)) f.1 f.2 := by
  intro f hf
  have hc := chainsCheck_ok
  simp only [chainsCheckIn, List.all_eq_true] at hc
  have := hc _ (bitsOf_mem S hS hne h2) f hf
  simpa [rootsL, edgesL] using connected_of_chainsOk (F := []) this [] (Nat.le_refl _) (by simp)

theorem ext_of_AOf {i : Nat} {r : Route} (h : AOf i r) :
    (communitiesOf r).contains externalTag = true := by
  rcases AOfIn_cases h with h | h | h <;> obtain ⟨_, a, ha, h1, _⟩ := h <;>
    simp [communitiesOf, ha, cExt_eq, h1]

theorem forTenants_of_PI {S : List Nat} {i : Nat} {r : Route} (h : PI S i r) :
    ForTenants S r := by
  intro t h1 h8
  obtain ⟨a, ha, hc⟩ := h.2 t h1 h8
  simp [communitiesOf, ha, cTen_eq t h1 h8, hc]

theorem target_of_edge (i : Fin network.size) (h : IsEdge network i) : (i, true) ∈ targetsL := by
  simp only [targetsL, targetsIn, List.mem_map, List.mem_filter, allFin, List.mem_filterMap,
    List.mem_range]
  refine ⟨i, ⟨⟨i.val, i.isLt, by simp [fin?]⟩, ?_⟩, rfl⟩
  simp only [IsEdge, hostOf, Fin.getElem_fin] at h
  simp [tierIn, h]

theorem requirement (p : Prefix) (S : List Nat) (Y : Fin network.size → RouterState)
    (hY : ∀ v, KeepsBlockP (blk p) (PI S v.val) (Y v))
    (hQ : ∀ f ∈ targetsL, QQ p f.1 f.2 (Y f.1)) : External.Requirement network p S Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · obtain ⟨r, hr, hn, _⟩ := hQ (i, true) (target_of_edge i hi)
    exact ⟨r, hr, hn⟩
  · have hfit := (Every.ofKeepsP (hY i)).2.2.1 r hr.1 (by simp [InBlock, blk, hr.2])
    exact ⟨ext_of_AOf hfit.1, forTenants_of_PI hfit⟩

theorem edges_ne (bits : List Bool) : ∀ e ∈ edgesL bits, e.src ≠ e.dst := by
  intro e he
  simp only [edgesL, edgesOf, List.mem_filterMap] at he
  obtain ⟨⟨u, v, c⟩, hm, he⟩ := he
  split at he
  · simp only [Option.some.injEq] at he
    subst he
    simp only [downInfo, List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨w, _, l, _, hl⟩ := hm
    split at hl
    · rename_i hd
      obtain ⟨u', hu', huv⟩ := Option.map_eq_some_iff.mp hl
      simp only [Prod.mk.injEq] at huv
      obtain ⟨rfl, rfl, rfl⟩ := huv
      intro h
      simp only [fin?] at hu'
      split at hu'
      · simp only [Option.some.injEq] at hu'
        subst hu'
        have h' : l.sender = w.val := congrArg Fin.val h
        rw [← h'] at hd
        simp only [isDownIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
        omega
      · cases hu'
    · cases hl
  · cases he

/-- **The CB-roots** (to do). -/
theorem root_ok (p : Prefix) (hp : External p) (S : List Nat) :
    ∀ r ∈ rootsL, ∀ Y x, Announced network p S [] r.router x →
      (∀ w, KeepsBlockP (blk p) (PI S w.val) (Y w)) →
      (∀ j ∈ r.own, QQ p r.router j (Y r.router)) →
      QQ p r.router r.concl (network.system.update r.router Y x) := by
  sorry

/-- **The CB-edges** (to do). -/
theorem edge_ok (p : Prefix) (hp : External p) (S : List Nat) :
    ∀ e ∈ edgesL (bitsOf S), ∀ Y x, Announced network p S [] e.dst x →
      (∀ w, KeepsBlockP (blk p) (PI S w.val) (Y w)) →
      QQ p e.src e.prem (Y e.src) → (∀ j ∈ e.own, QQ p e.dst j (Y e.dst)) →
      QQ p e.dst e.concl (network.system.update e.dst Y x) := by
  sorry

/-- The CB-graph for the prefix `p` announced for the tenants `S`. -/
def graph (p : Prefix) (S : List Nat) (hupd : ∀ v Y x, Announced network p S [] v x →
      (∀ w, KeepsBlockP (blk p) (PI S w.val) (Y w)) →
      KeepsBlockP (blk p) (PI S v.val) (network.system.update v Y x))
    (hroot : ∀ r ∈ rootsL, ∀ Y x, Announced network p S [] r.router x →
      (∀ w, KeepsBlockP (blk p) (PI S w.val) (Y w)) →
      (∀ j ∈ r.own, QQ p r.router j (Y r.router)) →
      QQ p r.router r.concl (network.system.update r.router Y x))
    (hedge : ∀ e ∈ edgesL (bitsOf S), ∀ Y x, Announced network p S [] e.dst x →
      (∀ w, KeepsBlockP (blk p) (PI S w.val) (Y w)) →
      QQ p e.src e.prem (Y e.src) → (∀ j ∈ e.own, QQ p e.dst j (Y e.dst)) →
      QQ p e.dst e.concl (network.system.update e.dst Y x))
    (hne : ∀ e ∈ edgesL (bitsOf S), e.src ≠ e.dst) :
    SystemCBGraph network.system (Announced network p S []) Bool ({} : RouterState) where
  Inv v x := KeepsBlockP (blk p) (PI S v.val) x
  Q := QQ p
  roots := rootsL
  edges := edgesL (bitsOf S)
  edge_ne := hne
  inv_empty _ := keepsBlockP_empty
  inv_update := hupd
  root_update := hroot
  edge_update := hedge

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  exact (graph p S (upd_ok p hp S) (root_ok p hp S) (edge_ok p hp S) (edges_ne _)).eventuallyStable
    (X := network.init) (fun _ => keepsBlockP_empty) targetsL (connected_targets S hS hne h2) _
    (fun Y hY hQ => requirement p S Y hY hQ)

end FatTree.Exits.K20
