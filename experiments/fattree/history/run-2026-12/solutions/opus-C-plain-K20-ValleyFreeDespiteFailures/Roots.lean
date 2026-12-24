import experiments.fattree.runs.trial.Cands
import experiments.fattree.runs.trial.Dom

/-!
# The converged predicates and the CB-roots

* `Qconn v X`: router `v` resolves the address of every BGP neighbor (its connected routes are
  in its main RIB). Reached in any update (a CB-root).
* `Qorig X`: the main RIB has `edge0_0`'s connected route for the destination. A CB-root of
  `edge0_0`.
* `Qbest ρ X`: for `edge0_0`, it selects its own route for the destination; for the others, it
  selects an active route for the destination, and every route for the destination in its main
  RIB and best paths has a shortest path (`ρ.d` ASes). A CB-root of `edge0_0` (given `Qorig`);
  a CB-edge over each link along which shortest routes move.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory

def Qconn (N : Network) (v : Fin N.size) (X : RouterState) : Prop :=
  ∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true

def Qorig (X : RouterState) : Prop :=
  ∃ y ∈ X.main, y.network = FatTree.dst ∧ y.bgp = none ∧ y.protocol = .connected ∧
    y.generated = false

def ShortAt (ρ : Role) (X : RouterState) : Prop :=
  (∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ (Rib.ofRoutes X.main).isActive r = true) ∧
  ∀ r, (r ∈ X.main ∨ r ∈ X.bgpBest) → r.network = FatTree.dst →
    ∀ a, r.bgp = some a → a.asPath.length = ρ.d

def Qbest (ρ : Role) (X : RouterState) : Prop :=
  match ρ with
  | .e00 => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ IfaceB .e00 r
  | ρ => ShortAt ρ X

theorem qbest_ne {ρ : Role} (h : ρ ≠ .e00) {X : RouterState} : Qbest ρ X = ShortAt ρ X := by
  cases ρ
  · exact absurd rfl h
  all_goals rfl

theorem main_has_base {st : RouterState} {base a b c d e : Array Route}
    (hmain : st.main = mainRib (base ++ a ++ b ++ c ++ d ++ e)) {y : Route} (hy : y ∈ base)
    (hnr : y.nonRouting = false) : ∃ y' ∈ st.main, y'.network = y.network := by
  rw [hmain]
  exact mainRib_nonempty ⟨y, by simp [hy], rfl, hnr⟩

section
variable (N : Network) (hN : N = network)
include hN

/-- **CB-root**: every update resolves the neighbors' addresses. -/
theorem root_conn (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin N.size, Inv w (Y w)) : Qconn N v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq N hN v Y x hx
  rw [heq]
  have hinv := inv_step N hN v Y x hx hY hst
  obtain ⟨_, _, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  intro l hl
  obtain ⟨-, -, -, ⟨y, hy, hynet, hynr⟩, -⟩ := (rc N hN v).links l hl
  obtain ⟨y', hy', hy'n⟩ := main_has_base hmain hy hynr
  have hf : y'.nonForwarding = false := hinv.2.tables.1 y' hy'
  rw [hmain] at hy' ⊢
  exact resolvable_mainRib hy' hf (by decide) (hy'n.trans hynet)

/-- **CB-root** of `edge0_0`: every update puts its connected route in its main RIB. -/
theorem root_orig (v : Fin N.size) (hv : roleOf v = .e00) (Y : Fin N.size → RouterState)
    (x : Input) (hx : x = #[]) (hY : ∀ w : Fin N.size, Inv w (Y w)) :
    Qorig (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq N hN v Y x hx
  rw [heq]
  have hinv := inv_step N hN v Y x hx hY hst
  obtain ⟨_, _, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  obtain ⟨y, hy, hyn, hynr⟩ := e00_base N hN v ((role_e00 N hN v).mp hv)
  obtain ⟨y', hy', hy'n⟩ := main_has_base hmain hy hynr
  rw [hyn] at hy'n
  have hnr : y'.nonRouting = false := by rw [hmain] at hy'; exact mainRib_nonRouting hy'
  have hfit : P v y' := (Every.ofKeepsP hinv.1).1 y' hy' (by simp [InBlock, block, hy'n])
  have hfit' : Iface .e00 y' := hv ▸ hfit
  rcases hfit' with ⟨hb, hc, hg⟩ | ⟨a, -, -, -, hnr', -⟩
  · exact ⟨y', hy', hy'n, hb, hc, hg⟩
  · rw [hnr] at hnr'; cases hnr'

end

end FatTree.Plain.K20.Sol
