import experiments.fattree.runs.trial.Base

/-!
# The invariant: every router keeps the destination within its interface

`KeepsBlockP` with the interfaces `Iface`; an update keeps it (`inv_step`) by `step_blockP`,
whose conditions on the BGP links are the solver's (`inv_ok`) and on `edge0_0`'s origination
(`orig_fits`).
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

/-- The interface of router `k`. -/
def P (k : Nat) : Route → Prop := Iface (kind k)

/-- No announcements from outside. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x

theorem kind_le (i : Nat) : kind i ≤ 5 := by
  unfold kind kindOfHost
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem preOf_eq {k : Nat} (h : k ≠ 0) (h' : k ≤ 5) : PreOf k = Iface k := by
  match k, h, h' with
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl

theorem iface_eq {k : Nat} (h : k ≠ 0) (h' : k ≤ 5) : Iface k = IfX (dist k) (shape k) := by
  match k, h, h' with
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl

theorem ifX_bgp {d : Nat} {sh : Regex} {r : Route} (h : IfX d sh r) : r.isBgpRoute = true := by
  obtain ⟨hg, -, a, ha, -⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem recvOk_iface {k : Nat} {ip : Ip} {z : Route} (h : RecvOk k ip z) : Iface k z := by
  match k, h with
  | 0, h => exact h.elim
  | k + 1, h => exact h.1

theorem preOf0_iface {z : Route} (h : PreOf 0 z) : Iface 0 z := by
  obtain ⟨hg, a, ha, hr, hn⟩ := h
  refine ⟨hg, fun b hb => ?_⟩
  rw [ha] at hb; cases hb; exact ⟨hr, hn⟩

theorem net_of_inBlock {x : Route} (h : InBlock blk x) : x.network = dst := by
  simpa [InBlock, blk] using h

theorem keeps_states (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, _⟩
  · exact keepsBlockP_empty

theorem sender_lt {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := (f_links v l hl).1

theorem router_of_some {k : Router} {j : Nat} (hk : network.routers[j]? = some k) :
    ∃ h : j < network.size, k = network.routers[j] := by
  rw [Array.getElem?_eq_some_iff] at hk
  obtain ⟨h, rfl⟩ := hk
  exact ⟨h, rfl⟩

/-- The links of router `v` are in the table of the invariant. -/
theorem mem_allLinks (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (m : Bool) (hm : m = true → kind l.sender = 0) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := m,
       label := (if m then 10 else kind l.sender, kind v.val) } : LinkSpec (Nat × Nat)) ∈ allLinks := by
  unfold allLinks
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [f_index]
  cases m with
  | false => split <;> simp
  | true =>
    have := hm rfl
    simp [this]

/-- What a neighbor sends of its interface, imported, is what the receiver may get. -/
theorem send_ok (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (fun z => RecvOk (kind v.val) l.session.remoteIp z) k l.session.reverse
      network.routers[v].config l.session x := by
  obtain ⟨hlt, rfl⟩ := router_of_some hk
  have hcu := cfg_eq ⟨l.sender, hlt⟩
  have hcv := cfg_eq v
  rw [hcv]
  have hnet := net_of_inBlock hin
  have hvc := inv_ok _ (mem_allLinks v hl false (by simp))
  simp only [LinkTable.Vc, invTable, xfer, Bool.false_eq_true, ↓reduceIte] at hvc
  have hvc' := fun r h => hvc r (fun p hp => by cases hp; exact h)
  by_cases hk0 : kind l.sender = 0
  · have hx0 : Iface 0 x := by unfold P at hx; rw [hk0] at hx; exact hx
    cases hb : x.bgp with
    | some a =>
      have hpre : PreOf 0 x := ⟨hx0.1, a, hb, hx0.2 a hb⟩
      have hbgp : x.isBgpRoute = true := by simp [Route.isBgpRoute, hb, hx0.1]
      have ht := hvc' x hnet (by rw [hk0]; exact hpre)
      exact sendFitsP_of_bgp hcu hbgp ht
    | none =>
      have hvm := inv_ok _ (mem_allLinks v hl true (fun _ => hk0))
      simp only [LinkTable.Vc, invTable, xfer, ↓reduceIte] at hvm
      have hm := hvm x (fun p hp => by cases hp; exact hnet) ⟨hx0.1, hb⟩
      exact sendFitsP_of_main hcu (triple_bgp_none hb) (fun _ => ⟨hx0.1, hm⟩)
  · have hle := kind_le l.sender
    have hx' : IfX (dist (kind l.sender)) (shape (kind l.sender)) x := by
      unfold P at hx; rw [iface_eq hk0 hle] at hx; exact hx
    have ht := hvc' x hnet (by rw [preOf_eq hk0 hle]; unfold P at hx; exact hx)
    exact sendFitsP_of_bgp hcu (ifX_bgp hx') ht

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

set_option maxRecDepth 100000 in
/-- The conditions of `step_blockP` on router `v`. -/
theorem blockRouter (v : Fin network.size) : BlockRouterP network blk P M network.routers[v] := by
  have hidx := f_index v
  obtain ⟨p, hp, -, hagg⟩ := f_bgp v
  refine ⟨?_, f_statics v, f_gen v, f_ospfLocal v, f_isis1 v, f_isis2 v, ?_, ?_, ?_⟩
  · intro y hy
    rcases f_base v y hy with h | ⟨h1, hb, hg, -⟩
    · exact fitsP_of_outside (outside_of_outsideB h)
    · intro _
      rw [hidx]
      unfold P
      rw [h1, kind1200]
      exact ⟨hg, fun a ha => by rw [hb] at ha; cases ha⟩
  · have h := f_ospf v
    simp only [Fin.getElem_fin] at h
    simp [OspfOwnP, h]
  · have h := f_isis v
    simp only [Fin.getElem_fin] at h
    simp [IsisOwnP, h]
  · refine ⟨f_ann v, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hagg, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp' name mech hm pol hpol x hx hin
      rw [hidx] at hx ⊢
      by_cases hk : kind v.val = 0
      · have h1200 := (f_kind v).mp hk
        have hx0 : Iface 0 x := by unfold P at hx; rw [hk] at hx; exact hx
        obtain ⟨vv, hvv⟩ := v
        simp only at h1200
        subst h1200
        have hc := cfg_eq ⟨1200, hvv⟩
        have hr : network.routers[1200]! = network.routers[(⟨1200, hvv⟩ : Fin network.size)] := by
          rw [getElem!_pos network.routers 1200 hvv]; rfl
        have h1 := bgpO1
        rw [hr, hp'] at h1; simp only [Option.map_some, Option.some.injEq] at h1
        have h2 := bgpO2
        rw [hr, hp'] at h2; simp only [Option.map_some, Option.some.injEq] at h2
        rw [hc] at hm hpol ⊢
        have ht := orig_fits p' h1 h2 name mech hm pol hpol x hx0 (net_of_inBlock hin)
        intro y hy _
        unfold P; rw [hk]
        exact preOf0_iface (of_triple ht hy y rfl)
      · have hx' : IfX (dist (kind v.val)) (shape (kind v.val)) x := by
          unfold P at hx; rw [iface_eq hk (kind_le _)] at hx; exact hx
        rw [redistribute_bgpRoute (ifX_bgp hx')]
        intro y hy; cases hy
    · intro ip s hs
      rw [f_ext v] at hs
      simp at hs
    · intro l hl k _
      exact (f_links v l hl).2.2.1
    · intro l hl k _
      exact (f_links v l hl).2.2.2.2.1
    · intro l hl k hk x hx hin
      rw [hidx]
      exact (send_ok v hl hk hx hin).mono fun z hz => recvOk_iface hz

/-- An update keeps the invariant. -/
theorem inv_step (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Inv v st := by
  have h := step_blockP (M := M) hst (blockRouter v) (by rw [f_index]; exact keeps_states Y hY _)
    (by simp) (fun l _ => keeps_states Y hY _) (fun l _ => keeps_states Y hY _)
    (fun l _ => keeps_states Y hY _)
  rw [f_index] at h
  exact h

end FatTree.Plain.K40.Sol
