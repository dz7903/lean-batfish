import experiments.fattree.runs.trial.Basics
import experiments.fattree.runs.trial.OriginVc
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Links2

/-!
# The invariant: every router keeps the destination's block within its interface

`step_blockP`, with the conditions of each link from the tables proved by the solver
(`keep_vc`, `main_vc`), and the origin's redistribution (`origin_redistribute`).
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-- The interfaces, by router index. -/
def P (i : Nat) : Route → Prop := Iface (clsOf i)

/-- Peers outside the network announce nothing. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem inB_iface {k : Cls} {r : Route} (h : InB k r) : Iface k r := by
  cases k <;> simp only [Iface] <;> first | exact Or.inr h | exact h

theorem isBgp_of_inB {k : Cls} {r : Route} (h : InB k r) : r.isBgpRoute = true := by
  obtain ⟨hg, -, a, ha, -⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem mem_allLinks (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session
       label := ⟨clsOf l.sender, clsOf v⟩ } : LinkSpec Lbl) ∈ allLinks := by
  unfold allLinks
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨network.routers[v], Array.getElem_mem_toList .., l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [idx_eq]

theorem sender_lt (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size ∧ l.sender ≠ v.val := by
  have h := (ok_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  have := h l hl
  exact ⟨this.1.1.2, this.1.2⟩

theorem cls_o_iff (i : Fin network.size) : clsOf i = .o ↔ i.val = originIdx := by
  have h := (ok_parts i).2.2.2.2.1
  constructor
  · intro hc; simpa [hc] using h
  · intro hi
    rw [hi] at h
    cases hc : clsOf i <;> simp_all

/-- What a neighbor sends of its routes in the block fits the receiver's interface. -/
theorem send_fits (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (k : Router) (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (P v) k l.session.reverse network.routers[v].config l.session x := by
  obtain ⟨hlt, -⟩ := sender_lt v hl
  have hk' : network.routers[l.sender] = k := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
  have hcu : k.config = configAt snapshot l.sender := hk' ▸ cfg_eq ⟨l.sender, hlt⟩
  rw [cfg_eq v]
  have hnet : x.network = FatTree.dst := by simpa [blk, InBlock] using hin
  by_cases hb : InB (clsOf l.sender) x
  · have hvc := keep_vc _ (mem_allLinks v hl) x (fun p hp => by
      simp only [keepTable, Option.some.injEq] at hp; rw [hnet, hp]) hb
    exact sendFitsP_of_bgp hcu (isBgp_of_inB hb) (triple_mono hvc fun o h z hz => inB_iface (h z hz))
  · -- Only the origin holds routes in the block without BGP attributes.
    have ho : clsOf l.sender = .o := by
      unfold P at hx; revert hx hb; cases clsOf l.sender <;> simp [Iface]
    have hx' : x.bgp = none ∧ x.generated = false := by
      unfold P at hx; rw [ho] at hx hb; simp only [Iface] at hx
      exact hx.resolve_right hb
    refine sendFitsP_of_main hcu (triple_bgp_none hx'.1) fun _ => ⟨hx'.2, ?_⟩
    have hmem : (LinkSpec.mk l.sender v.val l.session true ⟨clsOf l.sender, clsOf v⟩ : LinkSpec Lbl)
        ∈ mainTable.links := by
      simp only [mainTable, List.mem_map, List.mem_filter]
      exact ⟨_, ⟨mem_allLinks v hl, by simp [ho]⟩, rfl⟩
    have hvc := main_vc _ hmem x (fun p hp => by
      simp only [mainTable, Option.some.injEq] at hp; rw [hnet, hp]) hx'
    exact triple_mono hvc fun o h z hz => inB_iface (h z hz)


theorem getElem_origin (i : Fin network.size) (h : i.val = originIdx) :
    network.routers[i] = network.routers[originIdx]! := by
  obtain ⟨iv, hiv⟩ := i
  simp only at h
  subst h
  simp [getElem!_pos network.routers originIdx hiv]

theorem origin_bgp (i : Fin network.size) (h : i.val = originIdx) (p : BgpProcess)
    (hp : network.routers[i].bgp = some p) :
    p.independentNetworkPolicy = none ∧
      p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
  have ho := origin_ok
  simp only [originOkB, Bool.and_eq_true, beq_iff_eq] at ho
  rw [← getElem_origin i h, hp] at ho
  simp only [Option.map_some, Option.some.injEq] at ho
  exact ⟨ho.1.2, ho.2⟩

theorem origin_base (i : Fin network.size) (h : i.val = originIdx) :
    ∃ y ∈ network.routers[i].base, y.network = FatTree.dst ∧ y.admin = 0 ∧ y.metric = 0 ∧
      y.nonRouting = false ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected := by
  have ho := origin_ok
  simp only [originOkB, Bool.and_eq_true] at ho
  have := ho.1.1
  rw [← getElem_origin i h, Array.any_eq_true'] at this
  obtain ⟨y, hy, hc⟩ := this
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
  exact ⟨y, hy, hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

theorem origination (i : Fin network.size) (p : BgpProcess) (hp : network.routers[i].bgp = some p) :
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[i].config p →
    ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
    ∀ x, P i x → InBlock blk x →
      FitsOptP blk (P i) (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro name mech hnm pol hpol x hx hin
  by_cases hb : InB (clsOf i) x
  · rw [redistribute_bgpRoute (isBgp_of_inB hb)]
    intro y hy; cases hy
  · have ho : clsOf i = .o := by
      unfold P at hx; revert hx hb; cases clsOf i <;> simp [Iface]
    have hx' : x.bgp = none ∧ x.generated = false := by
      unfold P at hx; rw [ho] at hx hb; simp only [Iface] at hx
      exact hx.resolve_right hb
    have hi := (cls_o_iff i).mp ho
    obtain ⟨hnp, hrp⟩ := origin_bgp i hi p hp
    have hexp := (ok_parts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, List.mem_singleton,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hrp, cfg_eq i] at hpol
      simp only [Option.bind_some] at hpol
      rw [show (i : Nat) = originIdx from hi] at hpol ⊢
      have hnet : x.network = FatTree.dst := by simpa [blk, InBlock] using hin
      have ht := origin_redistribute p pol .redistribute hpol x hnet hx'.1 hx'.2
      intro y hy _
      rw [cfg_eq i, show (i : Nat) = originIdx from hi] at hy
      have := of_triple ht hy y rfl
      have ho' : clsOf originIdx = .o := hi ▸ ho
      unfold P; rw [ho']; exact inB_iface this.1
    · rw [hnp] at hpol; simp at hpol

theorem ospf_none (i : Fin network.size) : network.routers[i].ospf = none := by
  have := (ok_parts i).2.2.2.2.2.2.2.2.2.2.2.1
  simpa using this

theorem isis_none (i : Fin network.size) : network.routers[i].isis = none := by
  have := (ok_parts i).2.2.2.2.2.2.2.2.2.2.2.2.1
  simpa using this

/-- The conditions of every router. -/
theorem blockRouter (i : Fin network.size) : BlockRouterP network blk P M network.routers[i] := by
  obtain ⟨hidx, -, -, -, -, hbase, hstat, hgen, hol, hil1, hil2, -, -, hann, hbgp, hext, -, hlinks⟩ :=
    ok_parts i
  have hlinks' := hlinks
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    Bool.not_eq_true'] at hlinks'
  refine ⟨?_, hstat, hgen, hol, hil1, hil2, ?_, ?_, ?_⟩
  · rw [hidx]
    intro y hy hin
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      beq_iff_eq, Option.isNone_iff_eq_none] at hbase
    rcases hbase y hy with h | ⟨⟨hi, hb⟩, hg⟩
    · exact absurd hin (by simp [InBlock, h])
    · unfold P; rw [(cls_o_iff i).mpr hi]; exact Or.inl ⟨hb, by simpa using hg⟩
  · unfold OspfOwnP; rw [ospf_none i]; trivial
  · unfold IsisOwnP; rw [isis_none i]; trivial
  · refine ⟨hann, ?_, fun p hp => hidx ▸ origination i p hp, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hp] at hbgp
      simp only [Bool.and_eq_true] at hbgp
      exact hbgp.1
    · intro ip s hs
      simp only [Array.isEmpty_iff] at hext
      rw [hext] at hs; simp at hs
    · intro l hl k _
      exact (hlinks' l hl).1.1.1.1
    · intro l hl k _
      exact Array.all_eq_true'.mpr (hlinks' l hl).1.1.1.2
    · intro l hl k hk x hx hin
      rw [hidx]; exact send_fits i l hl k hk x hx hin

theorem step_check : network.stepCheck = true := by native_decide

theorem states_keeps (Y : Fin network.size → RouterState) (hY : ∀ w : Fin network.size, KeepsBlockP blk (P w) (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  unfold Network.states
  by_cases hk : k < network.size
  · simp only [hk, ↓reduceDIte]; exact hY ⟨k, hk⟩
  · simp only [hk, ↓reduceDIte]; exact keepsBlockP_empty

/-- **Updates keep the invariant.** -/
theorem inv_step (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w : Fin network.size, KeepsBlockP blk (P w) (Y w)) :
    KeepsBlockP blk (P v) (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_ok network step_check v Y #[] (by simp)
  rw [heq]
  have := step_blockP hst (blockRouter v) (by rw [idx_eq]; exact states_keeps Y hY v)
    (by simp) (fun l _ => states_keeps Y hY _) (fun l _ => states_keeps Y hY _)
    (fun l _ => states_keeps Y hY _)
  rwa [idx_eq] at this

end FatTree.Irregular.K20.Proof
