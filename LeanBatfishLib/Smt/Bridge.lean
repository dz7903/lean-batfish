import LeanBatfishLib.Lemmas.Model.Confinement
import LeanBatfishLib.Smt.Private
import LeanBatfishLib.Smt.Specs

/-!
# The configurations of a built network

`Network.build` makes one router per configuration and VRF of the snapshot, then only adds
links to them. So every router's configuration is one of the snapshot's
(`config_mem_of_build`). With the snapshot written out as a literal term, as
`batfish_snapshot` does, and hostnames telling configurations apart, a router's configuration
is then a literal term (`config_eq_of_hostname`), which the verification conditions of its
links can be run on. The kernel cannot evaluate `Network.build` itself.
-/

namespace LeanBatfish.Model

open LeanBatfish.Smt

/-- A loop in `EvalM` keeps an invariant of its state that each step keeps. -/
theorem forIn_list_inv {α β : Type} (P : β → Prop) :
    ∀ (xs : List α) (init : β) (f : α → β → EvalM (ForInStep β)) (b : β), P init →
      (∀ x ∈ xs, ∀ c, P c → ∀ st, f x c = .ok st → P st.value) → forIn xs init f = .ok b → P b
  | [], init, f, b, hi, _, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hi
  | x :: xs, init, f, b, hi, hs, h => by
    rw [List.forIn_cons] at h
    obtain ⟨st, hst, h⟩ := bind_ok h
    have hst' := hs x (by simp) init hi st hst
    cases st with
    | done c => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hst'
    | yield c =>
      exact forIn_list_inv P xs c f b hst' (fun y hy => hs y (List.mem_cons_of_mem _ hy)) h

theorem forIn_array_inv {α β : Type} (P : β → Prop) (xs : Array α) (init : β)
    (f : α → β → EvalM (ForInStep β)) (b : β) (hi : P init)
    (hs : ∀ x ∈ xs, ∀ c, P c → ∀ st, f x c = .ok st → P st.value) (h : forIn xs init f = .ok b) :
    P b := by
  rw [← Array.forIn_toList] at h
  exact forIn_list_inv P xs.toList init f b hi (fun x hx => hs x (Array.mem_toList_iff.mp hx)) h

variable (s : Snapshot)

/-- Every router's configuration is one of the snapshot's. -/
def ConfigsIn (routers : Array Router) : Prop := ∀ r ∈ routers, r.config ∈ s.configs

theorem configsIn_modify {routers : Array Router} (h : ConfigsIn s routers) (i : Nat)
    (f : Router → Router) (hf : ∀ r, (f r).config = r.config) : ConfigsIn s (routers.modify i f) := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hr
  rw [Array.getElem_modify]
  split
  · rw [hf]; exact h _ (Array.getElem_mem _)
  · exact h _ (Array.getElem_mem _)

theorem configsIn_push {routers : Array Router} (h : ConfigsIn s routers) {r : Router}
    (hr : r.config ∈ s.configs) : ConfigsIn s (routers.push r) := by
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h x hx
  · exact hr

open Std.WP in
/-- What a triple about a computation of `EvalM` says of a result. -/
theorem of_triple {α : Type} {x : EvalM α} {Q : α → Prop}
    (ht : Triple x True Q (fun _ => True)) {a : α} (h : x = .ok a) : Q a := by
  have := (Triple.iff.mp ht) trivial
  subst h
  exact this

/-- A step of a loop over routers that keeps every router's configuration: it yields or ends
with routers changed by `Array.modify` on fields other than the configuration, or fails. -/
macro "configs_step" hb:ident hst:ident : tactic => `(tactic| (
  iterate 16 (all_goals try (first
    | (split at $hst:ident)
    | (obtain ⟨_, h0, $hst:ident⟩ := bind_ok $hst:ident
       try (change Except.error _ = Except.ok _ at h0; cases h0))
    | (change Except.ok _ = Except.ok _ at $hst:ident; injection $hst:ident with h1; subst h1
       dsimp only [ForInStep.value]
       first
       | exact $hb:ident
       | (refine LeanBatfish.Model.configsIn_modify _ $hb:ident _ _ ?_; intro; rfl))))))

theorem routerOf_config {i : Nat} {c : Configuration} {v : Vrf} {anns : Array Announcement}
    {r : Router} (h : (private% LeanBatfish.Model.Network.routerOf) i c v anns = .ok r) :
    r.config = c := by
  revert h
  private_unfold LeanBatfish.Model.Network.routerOf
  intro h
  repeat (first
    | (obtain ⟨_, _, h⟩ := bind_ok h)
    | (split at h)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl)
    | (simp only [] at h))

set_option maxHeartbeats 2000000 in
theorem config_mem_of_build {m : String → Bool} {n : Network} (h : Network.build s m = .ok n) :
    ConfigsIn s n.routers := by
  unfold Network.build at h
  dsimp only at h
  -- One router per configuration and VRF.
  obtain ⟨r1, h1, h⟩ := bind_ok h
  have i1 : ConfigsIn s r1 := by
    refine forIn_array_inv _ _ _ _ _ (by intro r hr; simp at hr) ?_ h1
    intro c hc b hb st hst
    obtain ⟨r', h', hst⟩ := bind_ok hst
    simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst
    refine forIn_array_inv _ _ _ _ _ hb ?_ h'
    intro x _ b hb st hst
    obtain ⟨_, v⟩ := x
    obtain ⟨rt, hrt, hst⟩ := bind_ok hst
    simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst
    exact configsIn_push s hb (by rw [routerOf_config hrt]; exact (Array.mem_filter.mp hc).1)
  -- Forwarding links.
  obtain ⟨r2, h2, h⟩ := bind_ok h
  have i2 : ConfigsIn s r2 := by
    refine forIn_array_inv _ _ _ _ _ i1 ?_ h2
    intro e _ b hb st hst
    repeat (first
      | (split at hst)
      | (obtain ⟨a, ha, hst⟩ := bind_ok hst
         simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst
         exact forIn_array_inv _ _ _ _ _ hb (fun _ _ c hc st hst => by
           simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst
           dsimp only [ForInStep.value]
           refine configsIn_modify _ hc _ _ ?_; intro; rfl) ha)
      | (simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst; dsimp only [ForInStep.value]; exact hb))
  -- OSPF adjacencies.
  obtain ⟨r3, h3, h⟩ := bind_ok h
  have i3 : ConfigsIn s r3 := by
    refine forIn_array_inv _ _ _ _ _ i2 ?_ h3
    intro e _ b hb st hst
    configs_step hb hst
  -- IS-IS adjacencies.
  obtain ⟨r4, h4, h⟩ := bind_ok h
  have i4 : ConfigsIn s r4 := by
    refine forIn_array_inv _ _ _ _ _ i3 ?_ h4
    intro e _ b hb st hst
    repeat (first
      | (split at hst)
      | (obtain ⟨a, ha, hst⟩ := bind_ok hst
         simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst
         dsimp only [ForInStep.value]
         exact forIn_array_inv _ _ _ _ _ hb (fun _ _ c hc st hst => by
           simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst
           dsimp only [ForInStep.value]
           refine configsIn_modify _ hc _ _ ?_; intro; rfl) ha)
      | (simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst; dsimp only [ForInStep.value]; exact hb))
  -- BGP sessions.
  obtain ⟨r5, h5, h⟩ := bind_ok h
  have i5 : ConfigsIn s r5 := by
    refine forIn_array_inv _ _ _ _ _ i4 ?_ h5
    intro e _ b hb st hst
    configs_step hb hst
  -- Add-path sessions.
  obtain ⟨r6, h6, h⟩ := bind_ok h
  have i6 : ConfigsIn s r6 := by
    refine forIn_array_inv _ _ _ _ _ i5 ?_ h6
    intro r _ b hb st hst
    obtain ⟨a, ha, hst⟩ := bind_ok hst
    have hia : ConfigsIn s a := by
      refine forIn_array_inv _ _ _ _ _ hb ?_ ha
      intro l _ c hc st2 hst2
      configs_step hc hst2
    configs_step hia hst
  -- Peers outside the snapshot.
  obtain ⟨r7, h7, h⟩ := bind_ok h
  have i7 : ConfigsIn s r7 := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h7
    refine forIn_list_inv _ _ _ _ _ i6 ?_ h7
    intro i _ b hb st hst
    split at hst
    · obtain ⟨a, ha, hst⟩ := bind_ok hst
      have hia : ConfigsIn s a := by
        refine forIn_array_inv _ _ _ _ _ hb ?_ ha
        intro peer _ c hc st2 hst2
        configs_step hc hst2
      configs_step hia hst
    · configs_step hb hst
  change Except.ok _ = Except.ok _ at h
  injection h with h
  subst h
  exact i7

/-- Every router of a snapshot's network has one of the snapshot's configurations. -/
theorem config_mem_of_ofSnapshot {m : String → Bool} (i : Fin (Network.ofSnapshot s m).size) :
    (Network.ofSnapshot s m).routers[i].config ∈ s.configs := by
  have key : ∀ N, N = Network.ofSnapshot s m → ∀ i : Fin N.size, N.routers[i].config ∈ s.configs := by
    intro N hN i
    unfold Network.ofSnapshot at hN
    split at hN
    · rename_i n hn
      subst hN
      exact config_mem_of_build s hn _ (Array.getElem_mem _)
    · subst hN
      have h0 : (default : Network).size = 0 := rfl
      exact absurd i.isLt (by omega)
  exact key _ rfl i

/-- Exactly one configuration of the snapshot has hostname `h`. -/
def uniqueHost (h : String) : Bool := (s.configs.filter (·.hostname == h)).size == 1

/-- With a unique hostname, a router's configuration is the snapshot's configuration of that
hostname. -/
theorem config_eq_of_hostname {c : Configuration} (hc : c ∈ s.configs) {j : Nat}
    (hj : j < s.configs.size) (hu : uniqueHost s s.configs[j].hostname = true)
    (hname : c.hostname = s.configs[j].hostname) : c = s.configs[j] := by
  simp only [uniqueHost, beq_iff_eq] at hu
  obtain ⟨x, hx⟩ := Array.size_eq_one_iff.mp hu
  have h1 : c ∈ s.configs.filter (·.hostname == s.configs[j].hostname) :=
    Array.mem_filter.mpr ⟨hc, by simp [hname]⟩
  have h2 : s.configs[j] ∈ s.configs.filter (·.hostname == s.configs[j].hostname) :=
    Array.mem_filter.mpr ⟨Array.getElem_mem _, by simp⟩
  rw [hx] at h1 h2
  simp only [Array.mem_singleton] at h1 h2
  rw [h1, h2]
