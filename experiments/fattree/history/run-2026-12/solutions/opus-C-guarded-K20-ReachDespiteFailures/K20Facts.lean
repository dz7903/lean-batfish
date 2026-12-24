import experiments.fattree.runs.trial.K20Tables
import experiments.fattree.runs.trial.K20Orig
import experiments.fattree.runs.trial.CB

/-!
# The facts of the proof for the fat tree with 20 pods (`guarded`)

Structural checks of the network, decided by `native_decide` (they mention no route a link
carries: indices, hostnames, connected subnets, which policies and processes are configured),
and the verification conditions of the links, from the tables proved by the solver
(`K20Tables`) and `edge0_0`'s redistribution (`K20Orig`).
-/

namespace FatTree.GuardedProof.K20

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Guarded.K20.network FatTree.Guarded.K20.snapshot

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP
open FatTree.Guarded.K20

/-- The structural checks of every router. -/
def checks : Bool :=
  (List.finRange network.size).all fun v =>
    network.routers[v].index == v.val &&
    structB role network.routers[v] &&
    network.routers[v].config.hostname == (snapshot.configs[v.val]!).hostname &&
    decide (v.val < snapshot.configs.size) &&
    uniqueHost snapshot (snapshot.configs[v.val]!).hostname &&
    network.routers[v].bgpLinks.all (fun l => l.sender != v.val && decide (l.sender < network.size)) &&
    (role v.val != 0 || v.val == 300)

/-- What `edge0_0`'s redistribution reads of its configuration and BGP process. -/
def e0Checks : Bool :=
  decide (300 < network.size) &&
  (match network.routers[300]!.bgp with
    | some p => p.routerId == ⟨2886729838⟩ && p.ebgpAdminCost == 20 &&
        p.redistributionPolicy == some redist && p.independentNetworkPolicy == none
    | none => false) &&
  Policy.useOutputAttributesFor network.routers[300]!.config == false &&
  ((snapshot.configs[300]!).routingPolicies.find? redist).isSome &&
  network.routers[300]!.base.all fun x => x.network != dst ||
    (x.protocol == .connected && x.bgp.isNone && !x.generated)

theorem checks_ok : checks = true := by native_decide
theorem e0Checks_ok : e0Checks = true := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem check_at (v : Fin network.size) :
    network.routers[v].index = v.val ∧ structB role network.routers[v] = true ∧
    network.routers[v].config.hostname = (snapshot.configs[v.val]!).hostname ∧
    v.val < snapshot.configs.size ∧
    uniqueHost snapshot (snapshot.configs[v.val]!).hostname = true ∧
    (∀ l ∈ network.routers[v].bgpLinks, l.sender ≠ v.val ∧ l.sender < network.size) ∧
    (role v.val = 0 → v.val = 300) := by
  have := List.all_eq_true.mp checks_ok v (List.mem_finRange v)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true', bne_iff_ne,
    ne_eq, Bool.or_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  refine ⟨h1, h2, h3, h4, h5, fun l hl => h6 l hl, fun h0 => ?_⟩
  rcases h7 with h | h
  · exact absurd h0 h
  · exact h

theorem role_lt (k : Nat) : role k < 10 := by
  unfold role roleOf
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

theorem cfg_eq (v : Fin network.size) : network.routers[v].config = snapshot.configs[v.val]! := by
  obtain ⟨_, _, hname, hlt, hu, _⟩ := check_at v
  have hmem : network.routers[v].config ∈ snapshot.configs := by
    have key : ∀ N, N = Network.ofSnapshot snapshot → ∀ i : Fin N.size,
        N.routers[i].config ∈ snapshot.configs := by
      intro N hN i; subst hN; exact config_mem_of_ofSnapshot snapshot i
    exact key network (by unfold network; rfl) v
  rw [getElem!_pos snapshot.configs v.val hlt] at hname hu ⊢
  exact config_eq_of_hostname snapshot hmem hlt hu hname

theorem sender_eq {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    ∃ h : l.sender < network.size, k = network.routers[l.sender] := by
  have hs := ((check_at v).2.2.2.2.2.1 l hl).2
  refine ⟨hs, ?_⟩
  rw [Array.getElem?_eq_getElem hs] at hk
  injection hk with hk
  exact hk.symm

theorem mem_linkSpecs {main : Bool} {keep : Nat → Bool} (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hk : keep (10 * role l.sender + role v) = true) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main,
       label := 10 * role l.sender + role v } : LinkSpec Nat) ∈ linkSpecs main keep := by
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  refine List.mem_filterMap.mpr ⟨l, ?_, ?_⟩
  · rw [getElem!_pos network.routers v.val v.isLt]
    exact Array.mem_toList_iff.mpr hl
  · simp [hk]

theorem configAt_sender {v : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) : configAt snapshot l.sender = k.config := by
  obtain ⟨hs, rfl⟩ := sender_eq hl hk
  rw [configAt_eq]
  exact (cfg_eq ⟨l.sender, hs⟩).symm

theorem configAt_receiver (v : Fin network.size) :
    configAt snapshot v.val = network.routers[v].config := by
  rw [configAt_eq, cfg_eq v]

/-- **The facts.** -/
theorem facts : Facts network role where
  idx v := (check_at v).1
  stepOk := stepCheck_ok
  roleLt := role_lt
  struct v := (check_at v).2.1
  keep v l hl k hk x hnet hpre := by
    have := keep_ok _ (mem_linkSpecs (main := false) (keep := fun _ => true) v hl rfl) x
      (fun p hp => by cases hp; exact hnet) hpre
    dsimp only [keepTable, mainTable, giveTable, xfer] at this
    rw [configAt_sender hl hk, configAt_receiver v] at this
    exact this
  main v l hl k hk h0 x hnet hpre := by
    have hlab : (10 * role l.sender + role v) / 10 == 0 := by
      rw [label_div (role_lt _), h0]; rfl
    have := main_ok _ (mem_linkSpecs (main := true) (keep := fun label => label / 10 == 0) v hl hlab)
      x (fun p hp => by cases hp; exact hnet) hpre
    dsimp only [keepTable, mainTable, giveTable, xfer] at this
    rw [configAt_sender hl hk, configAt_receiver v] at this
    exact this
  give v l hl hg k hk x hnet hpre := by
    have := give_ok _ (mem_linkSpecs (main := false) (keep := giveLabel) v hl hg) x
      (fun p hp => by cases hp; exact hnet) hpre
    dsimp only [keepTable, mainTable, giveTable, xfer] at this
    rw [configAt_sender hl hk, configAt_receiver v] at this
    exact this
  orig v h0 p hp name mech hmem pol hpol x hn hx := by
    have hv := (check_at v).2.2.2.2.2.2 h0
    have he := e0Checks_ok
    unfold e0Checks at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨⟨⟨⟨hlt, hb⟩, huse⟩, _⟩, _⟩ := he
    have hr : network.routers[v] = network.routers[300]! := by
      rw [getElem!_pos network.routers 300 hlt]
      have : v = ⟨300, hlt⟩ := Fin.ext hv
      subst this; rfl
    rw [← hr, hp] at hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨⟨hrid, hadm⟩, hrp⟩, hinp⟩ := hb
    rw [← hr] at huse
    have hcfg : network.routers[v].config = snapshot.configs[300]! := by rw [cfg_eq v, hv]
    unfold bgpOrigination at hmem
    rw [hrp, hinp] at hmem
    have hname : name = some redist ∧ mech = .redistribute := by
      split at hmem <;> simp at hmem
      all_goals first
        | exact hmem
        | (rcases hmem with h | h
           · exact h
           · rw [h.1] at hpol; cases hpol)
    obtain ⟨rfl, rfl⟩ := hname
    simp only [Option.bind_some] at hpol
    rw [hcfg] at hpol
    exact e0_orig _ p huse hrid hadm pol hpol x hn hx
  origGive v h0 p hp := by
    have hv := (check_at v).2.2.2.2.2.2 h0
    have he := e0Checks_ok
    unfold e0Checks at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨⟨⟨⟨hlt, hb⟩, huse⟩, hsome⟩, hbase⟩ := he
    have hr : network.routers[v] = network.routers[300]! := by
      rw [getElem!_pos network.routers 300 hlt]
      have : v = ⟨300, hlt⟩ := Fin.ext hv
      subst this; rfl
    rw [← hr, hp] at hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨⟨hrid, hadm⟩, hrp⟩, _⟩ := hb
    rw [← hr] at huse hbase
    have hcfg : network.routers[v].config = snapshot.configs[300]! := by rw [cfg_eq v, hv]
    obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨pol, by rw [hrp, Option.bind_some, hcfg]; exact hpol, ?_⟩
    intro x hx hn
    have := (Array.all_eq_true'.mp hbase) x hx
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    obtain ⟨⟨hpr, hbn⟩, hg⟩ := this
    exact e0_give _ p huse hrid hadm pol hpol x hn hpr hbn hg

theorem chains_ok : (targets network).all (fun f => LeanBatfish.Theory.IndexedCBGraph.chainsOk (cbRoots network role)
    (cbEdges network role) 9 f.1 f.2 (cert network role f)) = true := by native_decide

theorem noself (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks, l.sender ≠ v.val :=
  fun l hl => ((check_at v).2.2.2.2.2.1 l hl).1

end FatTree.GuardedProof.K20
