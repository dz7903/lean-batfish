import LeanBatfishLib.Lemmas.Forwarding.Resolution

/-!
# Forwarding actions

How the FIB turns routes into actions (`Network.fibActions`, `resolveActions`), compositionally:
a route out of an interface gives one forwarding action (`resolveActions_iface`); a route with a
next-hop address, in a VRF without resolution policy, gives the actions of the longest-matching
routes of its next hop (`resolveActions_ip`); a destination gives the actions of its
longest-matching routes (`fibActions_good`). Each lemma says that the actions are some, all
satisfying a property, when the parts' actions are.
-/

namespace LeanBatfish.Model

theorem mem_foldl_dedup {β : Type} [BEq β] [LawfulBEq β] (xs : List β) (init : Array β) (y : β) :
    y ∈ xs.foldl (fun acc a => if acc.contains a then acc else acc.push a) init ↔
      y ∈ init ∨ y ∈ xs := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split
    · rename_i h
      have := Array.contains_iff_mem.mp h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl this
        · exact Or.inr h
    · simp only [Array.mem_push]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

/-- Collecting the actions of each element, without repeats, keeps them all good, and has some
when an element has some. -/
theorem collect_actions {α : Type} (xs : Array α) (f : α → EvalM (Array FibAction))
    (P : FibAction → Prop)
    (h : ∀ x ∈ xs, ∃ acts, f x = .ok acts ∧ acts ≠ #[] ∧ ∀ a ∈ acts, P a) :
    ∃ out, (do
      let mut out := #[]
      for x in xs do
        for a in ← f x do
          if !out.contains a then out := out.push a
      return out : EvalM (Array FibAction)) = .ok out ∧ (xs ≠ #[] → out ≠ #[]) ∧ ∀ a ∈ out, P a := by
  have hin : ∀ (acts : Array FibAction) (out : Array FibAction),
      (forIn acts out fun a (r : Array FibAction) =>
        if (!r.contains a) = true then (pure (ForInStep.yield (r.push a)) : EvalM _)
        else pure (ForInStep.yield r)) =
      pure (acts.toList.foldl (fun r a => if r.contains a then r else r.push a) out) := by
    intro acts out
    rcases acts with ⟨l⟩
    rw [List.forIn_toArray]
    induction l generalizing out with
    | nil => rfl
    | cons a as ih =>
      simp only [List.forIn_cons, List.foldl_cons]
      by_cases hc : out.contains a
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ih out
      · simp only [hc, Bool.not_false, ↓reduceIte, pure_bind, Bool.false_eq_true]
        exact ih _
  simp only [hin]
  rcases xs with ⟨l⟩
  rw [List.forIn_toArray]
  simp only [List.mem_toArray] at h
  suffices ∀ (l : List α) (out : Array FibAction),
      (∀ x ∈ l, ∃ acts, f x = .ok acts ∧ acts ≠ #[] ∧ ∀ a ∈ acts, P a) → (∀ a ∈ out, P a) →
      ∃ out', (forIn l out fun x r => do
          let acts ← f x
          pure (ForInStep.yield (acts.toList.foldl (fun r a => if r.contains a then r else r.push a) r))) =
        .ok out' ∧ (out ≠ #[] ∨ l ≠ [] → out' ≠ #[]) ∧ ∀ a ∈ out', P a by
    obtain ⟨out', h1, h2, h3⟩ := this l #[] h (by simp)
    refine ⟨out', ?_, fun hne => h2 (Or.inr (by simpa using hne)), h3⟩
    simpa using h1
  intro l
  induction l with
  | nil => intro out _ hout; exact ⟨out, rfl, by simp, hout⟩
  | cons x xs ih =>
    intro out hl hout
    obtain ⟨acts, hf, hne, hP⟩ := hl x List.mem_cons_self
    have hP' : ∀ a ∈ acts.toList.foldl (fun r a => if r.contains a then r else r.push a) out, P a := by
      intro a ha
      rcases (mem_foldl_dedup _ _ _).mp ha with ha | ha
      · exact hout a ha
      · exact hP a (Array.mem_toList_iff.mp ha)
    obtain ⟨out', h1, h2, h3⟩ := ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hP'
    refine ⟨out', ?_, fun _ => h2 (Or.inl ?_), h3⟩
    · simp only [List.forIn_cons, hf, bind, Except.bind, pure, Except.pure]
      exact h1
    · intro he
      obtain ⟨a, ha⟩ : ∃ a, a ∈ acts := by
        rcases acts with ⟨_ | ⟨a, _⟩⟩
        · exact absurd rfl hne
        · exact ⟨a, by simp⟩
      have := (mem_foldl_dedup acts.toList out a).mpr (Or.inr (Array.mem_toList_iff.mpr ha))
      rw [he] at this; simp at this

/-- A route out of an interface resolves to that interface. -/
theorem resolveActions_iface {c : Configuration} {v : Vrf} {rib : Rib} {route : Route}
    {arpIp : Option Ip} {seen : List Prefix} {depth : Nat} {name : String} {nip : Option Ip}
    (hnh : route.nextHop = .iface name nip) (hd : depth ≤ fibMaxDepth) :
    resolveActions c v rib route arpIp seen depth = .ok #[.forward name (nip <|> arpIp)] := by
  rw [resolveActions]
  simp only [show ¬ depth > fibMaxDepth by omega, ↓reduceIte, hnh]
  rfl

/-- A route with a next-hop address, in a VRF without resolution policy, resolves to the actions
of the longest-matching routes of its next hop. -/
theorem resolveActions_ip {c : Configuration} {v : Vrf} {rib : Rib} {route : Route}
    {arpIp : Option Ip} {seen : List Prefix} {depth : Nat} {ip : Ip} (P : FibAction → Prop)
    (hv : v.resolutionPolicy = none) (hs : route.protocol ≠ .static) (hd : depth ≤ fibMaxDepth)
    (hnh : route.nextHop = .ip ip) (hne : Bgp.lpm rib ip ≠ #[])
    (hseen : ∀ y ∈ Bgp.lpm rib ip, y.network ∉ route.network :: seen)
    (h : ∀ y ∈ Bgp.lpm rib ip, ∃ acts,
      resolveActions c v rib y (some ip) (route.network :: seen) (depth + 1) = .ok acts ∧
        acts ≠ #[] ∧ ∀ a ∈ acts, P a) :
    ∃ out, resolveActions c v rib route arpIp seen depth = .ok out ∧ out ≠ #[] ∧ ∀ a ∈ out, P a := by
  have hal : fibResolutionAllowed c v route = fun _ => pure true := by
    funext y
    simp [fibResolutionAllowed, resolutionAllowed, hv, hs]
  obtain ⟨first, hfirst⟩ : ∃ first, (Bgp.lpm rib ip)[0]? = some first := by
    rcases hl : Bgp.lpm rib ip with ⟨_ | ⟨a, _⟩⟩
    · exact absurd hl hne
    · exact ⟨a, rfl⟩
  have hfm : first ∈ Bgp.lpm rib ip := Array.mem_of_getElem? hfirst
  have hnot : (route.network :: seen).contains first.network = false := by
    simpa using hseen first hfm
  obtain ⟨out, h1, h2, h3⟩ := collect_actions (Bgp.lpm rib ip)
    (fun y => resolveActions c v rib y (some ip) (route.network :: seen) (depth + 1)) P h
  refine ⟨out, ?_, h2 hne, h3⟩
  rw [resolveActions]
  simp only [show ¬ depth > fibMaxDepth by omega, ↓reduceIte, hnh, hal]
  rw [lpm_pure, pure_bind]
  simp only [hfirst, hnot, Bool.false_eq_true, ↓reduceIte]
  exact h1

/-- The FIB actions for a destination, when each longest-matching route resolves to good
actions. -/
theorem fibActions_good {r : Router} {main : Array Route} {dst : Ip} (P : FibAction → Prop)
    (hne : Bgp.lpm (Rib.ofRoutes main) dst ≠ #[])
    (h : ∀ route ∈ Bgp.lpm (Rib.ofRoutes main) dst, ∃ acts,
      resolveActions r.config r.vrf (Rib.ofRoutes main) route none [] 0 = .ok acts ∧
        acts ≠ #[] ∧ ∀ a ∈ acts, P a) :
    ∃ out, Network.fibActions r main dst = .ok out ∧ out ≠ #[] ∧ ∀ a ∈ out, P a := by
  obtain ⟨out, h1, h2, h3⟩ := collect_actions (Bgp.lpm (Rib.ofRoutes main) dst)
    (fun route => resolveActions r.config r.vrf (Rib.ofRoutes main) route none [] 0) P h
  exact ⟨out, h1, h2 hne, h3⟩

end LeanBatfish.Model
