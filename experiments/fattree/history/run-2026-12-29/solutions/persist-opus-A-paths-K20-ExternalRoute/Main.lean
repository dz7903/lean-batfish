import experiments.fattree.runs.trial.Run
import experiments.fattree.spec.Properties.External

/-!
# The property, from the checks

`main`: for a network whose routers pass the checks (`RouterOK`, `LiveOK`), the requirement is
eventually stable.
-/

namespace FT

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

def tierAt (N : Network) (i : Nat) (h : i < N.size) : Option Nat := FatTree.tier N.routers[i].config.hostname

theorem dep_eq (N : Network) (i : Nat) (h : i < N.size) :
    dep N i = match tierAt N i h with
      | some 0 => 2
      | some 1 => 1
      | _ => 0 := by
  unfold dep tierAt
  rw [getElem!_pos N.routers i h]
  rfl

/-- What the liveness argument needs of each router. -/
def LiveOK (N : Network) (T : Tab) (t : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < N.size),
    (tierAt N i hi = some 2 → ExtLive T t N.routers[i]) ∧
    (tierAt N i hi = some 1 → ∃ l ∈ N.routers[i].bgpLinks, LinkLive N T t i N.routers[i] l ∧
      ∃ h : l.sender < N.size, tierAt N l.sender h = some 2) ∧
    (tierAt N i hi = some 0 → ∃ l ∈ N.routers[i].bgpLinks, LinkLive N T t i N.routers[i] l ∧
      ∃ h : l.sender < N.size, tierAt N l.sender h = some 1)

def HasRoute (p : Prefix) (x : RouterState) : Prop := ∃ b ∈ x.bgpBest, b.network = p

def Fresh (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rest, x.main = mainRib (N.routers[i].base ++ rest)

theorem update_facts (N : Network) (hstep : N.stepCheck = true) (i : Fin N.size) (Y : N.system.States)
    (p : Prefix) (t : Nat) (x : Input) (hx : FatTree.Announced N p t i x) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st ∧
      Fresh N i st := by
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨_, _, _, _, _, h⟩ := hx.1 a ha
    rw [h]; rfl
  obtain ⟨st, hst, hup⟩ := update_ok N hstep i Y x hnh
  refine ⟨st, hst, hup, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have e6 : ∀ a b c d e f : Array Route, a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ c ++ d ++ e ++ f) := by
    intros; simp [Array.append_assoc]
  rw [e6] at hmain
  exact ⟨_, hmain⟩

theorem main (N : Network) (p : Prefix) (hp : FatTree.External p) (t : Nat)
    (T : Tab) (hT : tabOK T = true)
    (hpres : presvCheck = true) (hstep : N.stepCheck = true)
    (hok : ∀ (j : Nat) (hj : j < N.size), RouterOK N T t j N.routers[j])
    (hlive : LiveOK N T t) :
    N.system.EventuallyStable (FatTree.Announced N p t) N.init (FatTree.External.Requirement N p t) := by
  intro ψ hfair env henv
  -- the invariant, at all times
  have hinv : ∀ s (i : Fin N.size), SInv N p t i (N.system.run ψ env N.init s i) := by
    apply System.run_invariant_adm N.system (FatTree.Announced N p t) (fun i x => SInv N p t i x)
      N.init
    · intro i r hr; simp [Network.init] at hr
    · intro i Y x hx hY
      obtain ⟨st, hst, hup, _⟩ := update_facts N hstep i Y p t x hx
      rw [hup]
      exact step_inv N p hp t T hT hok i Y hY x hx st hst
    · exact henv
  have hupdFresh : ∀ s (i : Fin N.size), 0 < s → ψ.active s i = true →
      Fresh N i (N.system.run ψ env N.init s i) := by
    intro s i hs ha
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [run_succ_active N.system ψ env N.init i s' ha]
    obtain ⟨st, _, hup, hfr⟩ := update_facts N hstep i _ p t _ (henv _ i)
    rw [hup]; exact hfr
  obtain ⟨TA, hTA⟩ := bound_all (fun (i : Fin N.size) s => Fresh N i (N.system.run ψ env N.init s i))
    (fun i => by
      obtain ⟨a, ha0, ha⟩ := hfair.1 i 0
      exact ⟨a, after_update N.system ψ env N.init i (Fresh N i) 0 (fun s hs ha => hupdFresh s i hs ha)
        a ha0 ha⟩)
  obtain ⟨TB, hAB, hTB⟩ := fresh_after ψ hfair TA
  -- the cores
  have hcoreRoute : ∀ (i : Fin N.size), tierAt N i i.2 = some 2 → ∀ s, TB < s → ψ.active s i = true →
      HasRoute p (N.system.run ψ env N.init s i) := by
    intro i hti s hs ha
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [run_succ_active N.system ψ env N.init i s' ha]
    obtain ⟨st, hst, hup, _⟩ := update_facts N hstep i _ p t _ (henv _ i)
    rw [hup]
    obtain ⟨rest, hrest⟩ := hTA i _ (hTB (s' + 1) (by omega) i i)
    exact step_route_ext N p hp t T hT hok i _ _ (henv _ i) hti st hst rest hrest ((hlive i i.2).1 hti)
  obtain ⟨TC, hTC⟩ := bound_all
    (fun (i : Fin N.size) s => tierAt N i i.2 = some 2 → HasRoute p (N.system.run ψ env N.init s i))
    (fun i => by
      by_cases hti : tierAt N i i.2 = some 2
      · obtain ⟨a, ha0, ha⟩ := hfair.1 i TB
        exact ⟨a, fun s hs _ => after_update N.system ψ env N.init i (HasRoute p) TB
          (fun s hs ha => hcoreRoute i hti s hs ha) a ha0 ha s hs⟩
      · exact ⟨0, fun s _ h => absurd h hti⟩)
  obtain ⟨TD, hCD, hTD⟩ := fresh_after ψ hfair (max TC TB)
  -- the aggregation routers
  have haggRoute : ∀ (i : Fin N.size), tierAt N i i.2 = some 1 → ∀ s, TD < s → ψ.active s i = true →
      HasRoute p (N.system.run ψ env N.init s i) := by
    intro i hti s hs ha
    obtain ⟨l, hl, hll, hsnd, htc⟩ := (hlive i i.2).2.1 hti
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [run_succ_active N.system ψ env N.init i s' ha]
    obtain ⟨st, hst, hup, _⟩ := update_facts N hstep i _ p t _ (henv _ i)
    rw [hup]
    have hdt := hTD (s' + 1) (by omega)
    obtain ⟨rest, hrest⟩ := hTA i (ψ.dataTime (s' + 1) i i) (by have := hdt i i; omega)
    obtain ⟨z, hz, hzp⟩ := hTC ⟨l.sender, hsnd⟩ (ψ.dataTime (s' + 1) i ⟨l.sender, hsnd⟩)
      (by have := hdt i ⟨l.sender, hsnd⟩; omega) htc
    exact step_route_link N p hp t T hT hok i _ (fun k => hinv _ k) _ st hst rest hrest l hl hll z hz hzp
  obtain ⟨TE, hTE⟩ := bound_all
    (fun (i : Fin N.size) s => tierAt N i i.2 = some 1 → HasRoute p (N.system.run ψ env N.init s i))
    (fun i => by
      by_cases hti : tierAt N i i.2 = some 1
      · obtain ⟨a, ha0, ha⟩ := hfair.1 i TD
        exact ⟨a, fun s hs _ => after_update N.system ψ env N.init i (HasRoute p) TD
          (fun s hs ha => haggRoute i hti s hs ha) a ha0 ha s hs⟩
      · exact ⟨0, fun s _ h => absurd h hti⟩)
  obtain ⟨TF, hEF, hTF⟩ := fresh_after ψ hfair (max TE TD)
  -- the edge routers
  have hedgeRoute : ∀ (i : Fin N.size), tierAt N i i.2 = some 0 → ∀ s, TF < s → ψ.active s i = true →
      HasRoute p (N.system.run ψ env N.init s i) := by
    intro i hti s hs ha
    obtain ⟨l, hl, hll, hsnd, htc⟩ := (hlive i i.2).2.2 hti
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [run_succ_active N.system ψ env N.init i s' ha]
    obtain ⟨st, hst, hup, _⟩ := update_facts N hstep i _ p t _ (henv _ i)
    rw [hup]
    have hdt := hTF (s' + 1) (by omega)
    obtain ⟨rest, hrest⟩ := hTA i (ψ.dataTime (s' + 1) i i) (by have := hdt i i; omega)
    obtain ⟨z, hz, hzp⟩ := hTE ⟨l.sender, hsnd⟩ (ψ.dataTime (s' + 1) i ⟨l.sender, hsnd⟩)
      (by have := hdt i ⟨l.sender, hsnd⟩; omega) htc
    exact step_route_link N p hp t T hT hok i _ (fun k => hinv _ k) _ st hst rest hrest l hl hll z hz hzp
  obtain ⟨TG, hTG⟩ := bound_all
    (fun (i : Fin N.size) s => tierAt N i i.2 = some 0 → HasRoute p (N.system.run ψ env N.init s i))
    (fun i => by
      by_cases hti : tierAt N i i.2 = some 0
      · obtain ⟨a, ha0, ha⟩ := hfair.1 i TF
        exact ⟨a, fun s hs _ => after_update N.system ψ env N.init i (HasRoute p) TF
          (fun s hs ha => hedgeRoute i hti s hs ha) a ha0 ha s hs⟩
      · exact ⟨0, fun s _ h => absurd h hti⟩)
  refine ⟨TG, fun s hs => ⟨?_, ?_⟩⟩
  · intro i hedge
    obtain ⟨b, hb, hbn⟩ := hTG i s hs hedge
    exact ⟨b, hb, hbn⟩
  · intro i r hsel
    obtain ⟨hr, hrn⟩ := hsel
    obtain ⟨_, _, _, hpath, hf⟩ := hinv s i r (Or.inr (Or.inl hr)) hrn
    refine ⟨hf.2.1, ?_⟩
    intro u h1 h8
    obtain ⟨fab, asns, hpa, hlen, hd2, hfab, hasns, hcls⟩ := hpath
    unfold FatTree.InClass
    rw [hpa, presv_sound hpres u h1 h8 fab asns (by omega) (fun a ha => (hfab a ha).2) hasns]
    exact hcls u h1 h8

end FT
