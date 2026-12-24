import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Dyn

/-!
# The argument, for any network that passes the checks

`main_generic`: a network that passes the checks of `Checks.lean` satisfies the requirement of
VF, eventually and forever, when at most 19 links fail and every edge router has 20
link-disjoint chains from the origin.
-/

namespace FatTree.Trial.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable (net : Network) (U : Nat → Array Route)

/-- What every router keeps at every time. -/
def Inv (i : Fin net.size) (x : RouterState) : Prop := KeepsBlock blk (U i) x ∧ AllFwd x

theorem states_fin (Y : Fin net.size → RouterState) (k : Fin net.size) :
    net.states Y k.val = Y k := by
  simp [Network.states]

theorem states_inv {Y : Fin net.size → RouterState} (hY : ∀ k, Inv net U k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (net.states Y k) ∧ AllFwd (net.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

/-- The facts about the network the argument needs, computed. -/
structure Facts (e00 : Fin net.size) : Prop where
  step : net.stepCheck = true
  block : ∀ i : Fin net.size, net.blockRouterCheck blk U menu (rt net i) = true
  fwd : ∀ i : Fin net.size, fwdRouterB (rt net i) = true
  idx : ∀ i : Fin net.size, (rt net i).index = i.val
  noself : ∀ i : Fin net.size, ∀ l ∈ (rt net i).bgpLinks, l.sender ≠ i.val
  origin : originB (rt net e00) (U e00) = true
  valley : ∀ i : Fin net.size, ∀ r ∈ U i, blk r.network = true → ValleyFree net i r
  paths : ∀ e : Fin net.size, IsEdge net e → e = e00 ∨
    ∃ Ps : List (List (Fin net.size)), 20 ≤ Ps.length ∧
      (Ps.map (links net e00)).Pairwise Disjoint ∧
      ∀ P ∈ Ps, chainB net U e00 P = true ∧ P.getLastD e00 = e

section
variable {net U} {e00 : Fin net.size} (hf : Facts net U e00)
include hf

theorem update_step (i : Fin net.size) (Y : Fin net.size → RouterState) (x : Input)
    (hx : x = #[]) :
    ∃ st, (rt net i).step net.routers (net.states Y) x = .ok st ∧ net.system.update i Y x = st :=
  update_ok net hf.step i Y x (by simp [hx])

theorem inv_update (i : Fin net.size) (Y : Fin net.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ k, Inv net U k (Y k)) {st : RouterState}
    (hst : (rt net i).step net.routers (net.states Y) x = .ok st) : Inv net U i st := by
  have hall := states_inv net U hY
  have hidx := hf.idx i
  refine ⟨?_, ?_⟩
  · have := step_block (menu := menu) hst (hf.block i) (hall _).1
      (fun a ha => by subst hx; simp at ha) (fun l _ => (hall _).1) (fun l _ => (hall _).1)
      (fun l _ => (hall _).1)
    rw [hidx] at this; exact this
  · exact step_fwd hst (hf.fwd i) (fun k => (hall k).2) (fun a ha => by subst hx; simp at ha)

theorem always_inv (ψ : Schedule net.size) (env : net.system.Env)
    (henv : ∀ t i, Quiet net i (env t i)) :
    ∀ t i, Inv net U i (net.system.run ψ env net.init t i) := by
  refine net.system.run_invariant_adm (Quiet net) (Inv net U) net.init ?_ ?_ ψ env henv
  · intro i
    exact ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every, Network.init]⟩
  · intro i Y x hx hY
    obtain ⟨st, hst, hu⟩ := update_step hf i Y x hx
    rw [hu]
    exact inv_update hf i Y x hx hY hst


variable (ψ : Schedule net.size) (env : net.system.Env)

omit hf in
/-- Reading router `k` from router `i`. -/
theorem read_states (s : Nat) (i k : Fin net.size) :
    net.states (fun k => net.system.run ψ env net.init (ψ.dataTime s i k) k) k.val =
      net.system.run ψ env net.init (ψ.dataTime s i k) k :=
  states_fin net _ k
variable (henv : ∀ t i, Quiet net i (env t i))
include henv

/-- Every router that updates infinitely often is eventually always started. -/
theorem eventually_started (v : Fin net.size) (hlive : ψ.Live v) :
    ∃ T, ∀ t, T ≤ t → Started (rt net v) (net.system.run ψ env net.init t v) := by
  refine eventually_of_updates ψ env net.init v _ hlive 0 fun s _ _ => ?_
  obtain ⟨st, hst, hu⟩ := update_step hf v (fun k => net.system.run ψ env net.init (ψ.dataTime (s + 1) v k) k) (env (s + 1) v) (henv _ _)
  rw [hu]
  have hinv := inv_update hf v _ _ (henv (s + 1) v) (fun k => always_inv hf ψ env henv _ k) hst
  exact started_of_step hst hinv.2


/-- The origin eventually always has a best path for the destination. -/
theorem eventually_origin (hlive : ψ.Live e00) (hself : ψ.Fresh e00 e00) :
    ∃ T, ∀ t, T ≤ t → HasBest blk (net.system.run ψ env net.init t e00) := by
  obtain ⟨T, hT⟩ := read_eventually ψ env net.init hself _ (eventually_started hf ψ env henv e00 hlive)
  refine eventually_of_updates ψ env net.init e00 _ hlive T fun s hs _ => ?_
  obtain ⟨st, hst, hu⟩ := update_step hf e00 (fun k => net.system.run ψ env net.init (ψ.dataTime (s + 1) e00 k) k) (env (s + 1) e00) (henv _ _)
  rw [hu]
  have hinv := inv_update hf e00 _ _ (henv (s + 1) e00) (fun k => always_inv hf ψ env henv _ k) hst
  obtain ⟨p, hp, hka, hann, hagg, hext, hlink, ⟨c, hc, hnr, ha, hm, name, mech, hpol, pol, hfind,
    y, hy, hyb⟩, hU⟩ := originB_sound hf.origin
  refine hasBest_origin hst hp hinv.1 ?_ hka hann hagg hext hlink hc hnr ha hm hpol hfind hy hyb hU
  rw [hf.idx e00, read_states]
  exact hT _ hs


/-- Along a session that works, a best path for the destination eventually always reaches the
next router of a chain. -/
theorem eventually_link {u v : Fin net.size} (hlive : ψ.Live v) (hfresh : ψ.Fresh v u)
    (hself : ψ.Fresh v v)
    (hQ : ∃ T, ∀ t, T ≤ t → HasBest blk (net.system.run ψ env net.init t u))
    (hlink : linkOkB net U u v = true) (hrelay : relayB U (rt net v) = true) :
    ∃ T, ∀ t, T ≤ t → HasBest blk (net.system.run ψ env net.init t v) := by
  obtain ⟨T1, hT1⟩ := read_eventually ψ env net.init hfresh _ hQ
  obtain ⟨T2, hT2⟩ := read_eventually ψ env net.init hself _
    (eventually_started hf ψ env henv v hlive)
  refine eventually_of_updates ψ env net.init v _ hlive (max T1 T2) fun s hs _ => ?_
  obtain ⟨st, hst, hu⟩ := update_step hf v
    (fun k => net.system.run ψ env net.init (ψ.dataTime (s + 1) v k) k) (env (s + 1) v)
    (henv _ _)
  rw [hu]
  have hinv := inv_update hf v _ _ (henv (s + 1) v) (fun k => always_inv hf ψ env henv _ k) hst
  obtain ⟨l, hl, hsender, htr⟩ := linkOkB_sound net U hlink
  obtain ⟨k, pk, hk, hpk, hap, hexp, htr'⟩ := transferB_sound net U htr
  obtain ⟨hbase, ⟨p, hp⟩, hmp, hnr⟩ := relayB_sound U hrelay
  have hall := states_inv net U (fun k => always_inv hf ψ env henv (ψ.dataTime (s + 1) v k) k)
  refine hasBest_recv (U := U) (menu := menu) (N := net) hst (hf.block v) hbase
    (fun k => (hall k).1) (by rw [hf.idx v]; exact hinv.1) hp hmp hnr ?_ hl hk hpk hap hexp
    htr' ?_
  · rw [hf.idx v, read_states]
    exact hT2 _ (Nat.le_trans (Nat.le_max_right _ _) hs)
  · rw [hsender, read_states]
    exact hT1 _ (Nat.le_trans (Nat.le_max_left _ _) hs)

/-- Along a chain whose sessions work, a best path for the destination eventually always
reaches the end of the chain. -/
theorem eventually_chain {G : List (Fin net.size × Fin net.size)} (hψ : ψ.FairExcept G)
    (hG : ∀ v, (v, v) ∉ G) :
    ∀ (P : List (Fin net.size)) (u : Fin net.size),
      (∃ T, ∀ t, T ≤ t → HasBest blk (net.system.run ψ env net.init t u)) →
      chainB net U u P = true → (∀ l ∈ links net u P, l ∉ G) →
      ∃ T, ∀ t, T ≤ t → HasBest blk (net.system.run ψ env net.init t (P.getLastD u))
  | [], u, hQ, _, _ => hQ
  | v :: P, u, hQ, hc, hl => by
    simp only [chainB, Bool.and_eq_true] at hc
    have hv := eventually_link hf ψ env henv (hψ.1 v) (hψ.2 u v (hl (u, v) (by simp [links])))
      (hψ.2 v v (hG v)) hQ hc.1.1 hc.1.2
    have := eventually_chain hψ hG P v hv hc.2 (fun l hl' => hl l (by simp [links, hl']))
    rwa [List.getLastD_cons]

end


theorem le_foldr_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : α), a ∈ l → f a ≤ l.foldr (fun b acc => max (f b) acc) 0
  | [], _, h => by cases h
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max f l a h) (Nat.le_max_right _ _)

/-- Finitely many eventually-always facts hold together eventually always. -/
theorem uniform {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  classical
  let f := fun i => Classical.choose (h i)
  refine ⟨(List.finRange n).foldr (fun b acc => max (f b) acc) 0, fun t ht i => ?_⟩
  exact Classical.choose_spec (h i) t
    (Nat.le_trans (le_foldr_max f _ i (List.mem_finRange i)) ht)

theorem mem_bothWays {N : Network} {F : List (Fin N.size × Fin N.size)} {a b : Fin N.size}
    (h : (a, b) ∈ bothWays N F) : (a, b) ∈ F ∨ (b, a) ∈ F := by
  unfold bothWays at h
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨i, j⟩, hij, h⟩ := h
  rcases h with h | h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hij
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr hij

theorem main_generic {e00 : Fin net.size} (hf : Facts net U e00)
    (F : List (Fin net.size × Fin net.size)) (hF : ∀ l ∈ F, Link net l.1 l.2)
    (hk : F.length ≤ 19) :
    net.system.EventuallyStableExcept (bothWays net F) (Quiet net) net.init
      (ValleyFreeDespiteFailures.Requirement net) := by
  intro ψ hψ env henv
  have hG : ∀ v, (v, v) ∉ bothWays net F := by
    intro v hv
    have hv' : (v, v) ∈ F := by rcases mem_bothWays hv with h | h <;> exact h
    obtain ⟨l, hl, hs⟩ := hF _ hv'
    exact hf.noself v l hl hs
  -- Every edge router eventually always has a best path for the destination.
  have hedge : ∀ e : Fin net.size, ∃ T, ∀ t, T ≤ t → IsEdge net e →
      HasBest blk (net.system.run ψ env net.init t e) := by
    intro e
    by_cases he : IsEdge net e
    · rcases hf.paths e he with rfl | ⟨Ps, hlen, hdisj, hPs⟩
      · obtain ⟨T, hT⟩ := eventually_origin hf ψ env henv (hψ.1 _) (hψ.2 _ _ (hG _))
        exact ⟨T, fun t ht _ => hT t ht⟩
      · obtain ⟨L, hL, hclean⟩ := exists_clean F (Ps.map (links net e00)) hdisj
          (by simp; omega)
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hL
        obtain ⟨hc, hlast⟩ := hPs P hP
        have := eventually_chain hf ψ env henv hψ hG P e00
          (eventually_origin hf ψ env henv (hψ.1 _) (hψ.2 _ _ (hG _))) hc (fun l hl hlG => by
            rcases mem_bothWays (a := l.1) (b := l.2) hlG with h | h
            · exact (hclean l hl).1 h
            · exact (hclean l hl).2 h)
        rw [hlast] at this
        obtain ⟨T, hT⟩ := this
        exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := uniform _ hedge
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · obtain ⟨r, hr, hrb, _⟩ := hT t ht i hi
    exact ⟨r, hr, by simpa [blk] using hrb⟩
  · have hinv := always_inv hf ψ env henv t i
    have hrb : blk r.network = true := by simp [blk, hr.2]
    exact hf.valley i r ((Every.ofKeeps hinv.1).2.2.1 r hr.1 hrb) hrb

end FatTree.Trial.K40
