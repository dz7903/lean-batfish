import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Pass
import experiments.fattree.runs.trial.Fair

/-!
# The proof, assembled
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

def G1 (p : Prefix) (i : Fin network.size) (st : RouterState) : Prop :=
  Conn i st ∧ (isCore i → HasActive p st)
def G2 (p : Prefix) (i : Fin network.size) (st : RouterState) : Prop :=
  G1 p i st ∧ (isAggr i → HasActive p st)
def G3 (p : Prefix) (i : Fin network.size) (st : RouterState) : Prop :=
  G2 p i st ∧ (isEdge i → ∃ r, Selects st p r)

theorem isEdge_iff : ∀ i : Fin network.size, IsEdge network i ↔ isEdge i := by
  unfold IsEdge isEdge hostOf
  native_decide

theorem isCore_iff : ∀ i : Fin network.size, IsCore network i ↔ isCore i := by
  unfold IsCore isCore hostOf
  native_decide

variable {p : Prefix} {t : Nat}

theorem inv_init : ∀ i, InvS p t i (network.init i) := by
  intro i
  refine ⟨?_, ?_⟩
  · simp [AllFwd, Network.init, RouterState.routes, Every]
  · simp [Network.init]

theorem core_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    ∀ i (Y : network.system.States) x, Announced network p t i x →
      (∀ k, InvS p t k (Y k)) → (∀ k, Conn k (Y k)) → isCore i →
      HasActive p (network.system.update i Y x) := by
  intro i Y x hx hY hC hi
  exact active_of_best hp h1 h8 i Y hx hY
    (recv_wan hp h1 h8 i Y hx (hC i) ((isCore_iff i).mpr hi))

theorem aggr_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    ∀ i (Y : network.system.States) x, Announced network p t i x →
      (∀ k, InvS p t k (Y k)) → (∀ k, G1 p k (Y k)) → isAggr i →
      HasActive p (network.system.update i Y x) := by
  intro i Y x hx hY hG hi
  obtain ⟨l, hl, hs, hc, hpass⟩ := aggr_open (p := p) h1 h8 i hi
  exact active_of_best hp h1 h8 i Y hx hY
    (recv_link i Y hx hY (hG i).1 hl hs ((hG _).2 hc) hpass)

theorem edge_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    ∀ i (Y : network.system.States) x, Announced network p t i x →
      (∀ k, InvS p t k (Y k)) → (∀ k, G2 p k (Y k)) → isEdge i →
      ∃ r, Selects (network.system.update i Y x) p r := by
  intro i Y x hx hY hG hi
  obtain ⟨l, hl, hs, ha, hpass⟩ := edge_open (p := p) h1 h8 i hi
  obtain ⟨r, hr, hrp⟩ := recv_link i Y hx hY (hG i).1.1 hl hs ((hG _).2 ha) hpass
  exact ⟨r, hr, hrp⟩

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  intro ψ hψ env henv
  have hinv := System.run_invariant_adm _ _ (fun i => InvS p t i) _ inv_init
    (fun i Y x hx hY => inv_update hp h1 h8 i Y hx hY) ψ env henv
  have conn : ∀ i (Y : network.system.States) x, Announced network p t i x →
      (∀ k, InvS p t k (Y k)) → Conn i (network.system.update i Y x) :=
    fun i Y x hx hY => conn_update i Y hx fun k => (hY k).1
  have ev := eventually_step network.system (Announced network p t) network.init
    (fun i => InvS p t i) ψ hψ env henv hinv
  obtain ⟨T0, h0⟩ := ev (fun _ _ => True) (fun i st => Conn i st) ⟨0, fun _ _ _ => trivial⟩
    fun i Y x hx hY _ => conn i Y x hx hY
  obtain ⟨T1, h1'⟩ := ev (fun i st => Conn i st) (G1 p) ⟨T0, h0⟩
    fun i Y x hx hY hG => ⟨conn i Y x hx hY, core_step hp h1 h8 i Y x hx hY hG⟩
  obtain ⟨T2, h2'⟩ := ev (G1 p) (G2 p) ⟨T1, h1'⟩
    fun i Y x hx hY hG => ⟨⟨conn i Y x hx hY,
      core_step hp h1 h8 i Y x hx hY fun k => (hG k).1⟩, aggr_step hp h1 h8 i Y x hx hY hG⟩
  obtain ⟨T3, h3'⟩ := ev (G2 p) (G3 p) ⟨T2, h2'⟩
    fun i Y x hx hY hG => ⟨⟨⟨conn i Y x hx hY,
      core_step hp h1 h8 i Y x hx hY fun k => (hG k).1.1⟩,
      aggr_step hp h1 h8 i Y x hx hY fun k => (hG k).1⟩, edge_step hp h1 h8 i Y x hx hY hG⟩
  refine ⟨T3, fun s hs => ⟨fun i hi => (h3' s hs i).2 ((isEdge_iff i).mp hi), ?_⟩⟩
  intro i r ⟨hr, hrp⟩
  exact ((hinv s i).2 r (by simp [hr]) hrp).1

end FatTree.Paths.K4.Trial
