import experiments.fattree.runs.trial.Graph

/-!
# The CB-graph of a network that passes `netCheck`

* CB-roots: `conn` of every router (no premise), and `sel` of `edge0_0` (premise: its own
  `conn`).
* CB-edges: `sel` of `u` gives `sel` of `v` (with `v`'s own `conn`) over every BGP session of
  `v` from a router `u` one step closer to `edge0_0`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The CB-roots. -/
def rootsL (N : Network) (org : Nat) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    (if h : org < N.size then [{ router := ⟨org, h⟩, own := [.conn], concl := .sel }] else [])

/-- The CB-edges. -/
def edgesL (N : Network) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size ∧ dR N v = dR N l.sender + 1 then
        some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none

theorem mem_edgesL {N : Network} {e : Edge N.size Idx} (he : e ∈ edgesL N) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      dR N e.dst = dR N e.src + 1 ∧ e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel := by
  simp only [edgesL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, hle⟩ := he
  split at hle
  · rename_i h
    cases hle
    exact ⟨l, Array.mem_toList_iff.mp hl, rfl, h.2, rfl, rfl, rfl⟩
  · cases hle

theorem states_inv {N : Network} (Y : Fin N.size → RouterState) (hY : ∀ w : Fin N.size, InvN N w (Y w)) :
    ∀ k, InvN N k (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact invN_empty N k

theorem states_lt {N : Network} (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

/-- The update of router `v` with no input is the result of its step. -/
theorem update_step {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v.val].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y #[] = st :=
  update_ok N (check_parts hc).1 v Y #[] (by simp)

/-- The CB-graph. -/
def graph {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true) :
    SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv v s := InvN N v s
  Q v j s := QN N org cdst v j s
  roots := rootsL N org
  edges := edgesL N
  edge_ne e he := by
    obtain ⟨_, _, _, hd, _⟩ := mem_edgesL he
    intro heq
    rw [heq] at hd
    omega
  inv_empty v := invN_empty N v
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, hu⟩ := update_step hc v Y
    rw [hu]
    exact step_inv hc v.isLt (states_inv Y hY) hst
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, hu⟩ := update_step hc r.router Y
    rw [hu]
    simp only [rootsL, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨v, rfl⟩ | hr
    · exact conn_step hc v.isLt (states_inv Y hY) hst
    · split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        have hown' := hown .conn (by simp)
        rw [← states_lt Y] at hown'
        exact sel_origin_step hc (states_inv Y hY) hown' hst
      · cases hr
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, hu⟩ := update_step hc e.dst Y
    rw [hu]
    obtain ⟨l, hl, hls, hd, hprem, hownl, hconcl⟩ := mem_edgesL he
    rw [hconcl]
    rw [hprem, ← states_lt Y] at hsrc
    have hown' := hown .conn (by simp [hownl])
    rw [← states_lt Y] at hown'
    rw [← hls] at hsrc hd
    exact sel_edge_step hc e.dst.isLt (states_inv Y hY) hl hd hsrc hown' hst

/-- **Eventual stability by disjoint chains**, for a network that passes `netCheck`. -/
theorem stable_of_chains {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    (targets : List (Fin N.size × Idx)) (k : Nat) (cert : Fin N.size × Idx → List Chain)
    (hcert : ∀ f ∈ targets, chainsOk (rootsL N org) (edgesL N) k f.1 f.2 (cert f) = true)
    (φ : (Fin N.size → RouterState) → Prop)
    (hφ : ∀ Y : Fin N.size → RouterState, (∀ f ∈ targets, QN N org cdst f.1 f.2 (Y f.1)) → φ Y)
    (F F₀ : List (Fin N.size × Fin N.size)) (hk : F₀.length ≤ k)
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, sameLink x y = true) :
    N.system.EventuallyStableExcept F (Quiet N) N.init φ :=
  (graph hc).eventuallyStable_chains (X := N.init) (fun v => invN_empty N v) targets k cert hcert
    φ (fun Y _ hQ => hφ Y hQ) F F₀ hk hF

end FatTree.Trial
