import experiments.fattree.runs.trial.VF
import experiments.fattree.runs.trial.Invariant

/-!
# Every route in an interface is valley-free

`vf_of_iface`: a route in the interface of router `i`'s role is valley-free at `i`. The facts
it needs of the regexes (their inclusion in the patterns), of the patterns (the tiers of their
AS numbers) and of the hostnames (the tier of each router) are checked by computation; none
mentions a route.
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

attribute [local irreducible] FatTree.Irregular.K12.network LeanBatfish.Model.Network.ofSnapshot
  FatTree.Irregular.K12.snapshot LeanBatfish.Staged.configAt role

/-- The roles whose paths are not empty. -/
def pathRoles : List Role := [.a0, .c, .ap, .e0x, .ep]

/-- The tier of the AS numbers of a set of a pattern: that of its first. -/
def setTier (S : List Nat) : Nat := (FatTree.tierOfAs network S.head!).getD 0

/-- The checks on the regexes and the patterns. -/
def pathCheck : Bool :=
  pathRoles.all fun ρ =>
    (reOf ρ).dropEmpty.repFree && (reOf ρ).dropEmpty.anchorsSafe &&
    Cre.incl (findCre (reOf ρ)) (patsCre (pats ρ)) &&
    (pats ρ).all fun pat => !pat.isEmpty &&
      pat.all (fun S => S.all fun a => FatTree.tierOfAs network a == some (setTier S)) &&
      utd ((pat.map setTier).reverse ++ [roleTier ρ])

theorem pathCheck_ok : pathCheck = true := by native_decide

/-- The tier of each router is that of its role. -/
def tierCheck : Bool :=
  (List.finRange network.size).all fun i =>
    FatTree.tier (FatTree.hostOf network i) == some (roleTier (role i))

theorem tierCheck_ok : tierCheck = true := by native_decide

theorem tier_of (i : Fin network.size) :
    FatTree.tier (FatTree.hostOf network i) = some (roleTier (role i)) := by
  have h := List.all_eq_true.mp tierCheck_ok i (List.mem_finRange i)
  simpa using h

theorem utd_sound {l : List Nat} (h : utd l = true) : FatTree.UpThenDown l := by
  simp only [utd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem map_of_rel2 {g : Nat → Nat} : ∀ {as : List Nat} {pat : List (List Nat)},
    Rel2 (· ∈ ·) as pat → (∀ S ∈ pat, ∀ a ∈ S, g a = setTier S) → as.map g = pat.map setTier
  | [], [], .nil, _ => rfl
  | _ :: _, S :: _, .cons ha hrest, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h S (by simp) _ ha, map_of_rel2 hrest fun S' hS' => h S' (List.mem_cons_of_mem _ hS')⟩

theorem mapM_some {f : AsSet → Option Nat} {g : Nat → Nat} :
    ∀ (as : List Nat), (∀ a ∈ as, f (AsSet.single a) = some (g a)) →
      (as.map AsSet.single).mapM f = some (as.map g)
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.map_cons, List.mapM_cons, h a (by simp),
      mapM_some as (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem rel2_ne {as : List Nat} {pat : List (List Nat)} (h : Rel2 (· ∈ ·) as pat)
    (hp : pat ≠ []) : as ≠ [] := by
  cases h with
  | nil => exact absurd rfl hp
  | cons => simp

theorem rel2_mem {as : List Nat} {pat : List (List Nat)} (h : Rel2 (· ∈ ·) as pat) :
    ∀ a ∈ as, ∃ S ∈ pat, a ∈ S := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, ha⟩
    · obtain ⟨S, hS, haS⟩ := ih a h
      exact ⟨S, List.mem_cons_of_mem _ hS, haS⟩

/-- A path whose rendering a role's regex finds is valley-free at a router of that role. -/
theorem vf_of_find {ρ : Role} (hρ : ρ ∈ pathRoles) (i : Fin network.size) (hi : role i = ρ)
    (r : Route) (hf : Regex.find (reOf ρ) r.asPath.render = true) : FatTree.ValleyFree network i r := by
  have hc := List.all_eq_true.mp pathCheck_ok ρ hρ
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨hrep, hsafe⟩, hincl⟩, hpats⟩ := hc
  have hl := Cre.incl_sound hincl _ (lang_of_find (AsPath.plain_render _) hrep hsafe hf)
  rw [patsCre, Cre.lang_unionOf] at hl
  obtain ⟨c, hcm, hcl⟩ := hl
  obtain ⟨pat, hpat, rfl⟩ := List.mem_map.mp hcm
  obtain ⟨as, has, hw⟩ := lang_patCre pat _ hcl
  obtain ⟨⟨hne, htiers⟩, hutd⟩ := hpats pat hpat
  have hp := render_eq_join (rel2_ne has (by simpa using hne)) hw
  let g : Nat → Nat := fun a => (FatTree.tierOfAs network a).getD 0
  have hg : ∀ a ∈ as, FatTree.tierOfAs network a = some (g a) := by
    intro a ha
    obtain ⟨S, hS, haS⟩ := rel2_mem has a ha
    have := htiers S hS a haS
    simp [g, this]
  have hmap : as.map g = pat.map setTier := by
    refine map_of_rel2 has fun S hS a haS => ?_
    have := htiers S hS a haS
    simp [g, this]
  refine ⟨(as.map g).reverse ++ [roleTier ρ], ?_, ?_⟩
  · unfold FatTree.pathTiers
    rw [hp, ← List.map_reverse, mapM_some _ (fun a ha => ?_)]
    · simp only [tier_of i, hi, bind, Option.bind, pure, List.map_reverse]
      rfl
    · simp only [AsSet.single, Array.toList]
      exact hg a (List.mem_reverse.mp ha)
  · rw [hmap]; exact utd_sound hutd

theorem vf_of_empty (i : Fin network.size) (r : Route) (h : r.asPath = #[]) :
    FatTree.ValleyFree network i r := by
  refine ⟨[roleTier (role i)], ?_, [roleTier (role i)], [], by simp, by simp, by simp⟩
  unfold FatTree.pathTiers
  rw [h]
  simp [tier_of i, bind, Option.bind, pure]

/-- **Routes in the interfaces are valley-free.** -/
theorem vf_of_iface (i : Fin network.size) (r : Route) (h : Iface (role i) r) :
    FatTree.ValleyFree network i r := by
  rcases iface_cases h with ⟨_, a, hb, ha⟩ | ⟨_, hb, _⟩
  · have hpath : r.asPath = a.asPath := by simp [Route.asPath, hb]
    generalize hρ : role i = ρ at ha
    cases ρ with
    | e0 =>
      exact vf_of_empty i r (by rw [hpath]; exact (AsPath.render_eq_empty_iff _).mp ha.1)
    | a0 => exact vf_of_find (by simp [pathRoles]) i hρ r (by rw [hpath]; exact ha.1)
    | c => exact vf_of_find (by simp [pathRoles]) i hρ r (by rw [hpath]; exact ha.1)
    | ap => exact vf_of_find (by simp [pathRoles]) i hρ r (by rw [hpath]; exact ha.1)
    | e0x => exact vf_of_find (by simp [pathRoles]) i hρ r (by rw [hpath]; exact ha.1)
    | ep => exact vf_of_find (by simp [pathRoles]) i hρ r (by rw [hpath]; exact ha.1)
  · exact vf_of_empty i r (by simp [Route.asPath, hb])

end FatTree.Irregular.K12.VF
