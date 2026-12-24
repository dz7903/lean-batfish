import experiments.fattree.runs.trial.Facts

/-!
# What the links carry, from the verification conditions of the table

The verification conditions of `table` are proved by the solver (`Keep.lean`); here they are
hypotheses (`hvc`), turned into what an update needs: `SendFitsP` for the invariant, and the
route a link along a shortest path delivers.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem intf_12 {r : Route} : Intf 12 r = Origin r := rfl
theorem sel_12 {r : Route} : Sel 12 r = OwnBgp r := rfl

theorem intf_ne {v : Nat} (h : v ≠ 12) {r : Route} :
    Intf v r = Learned r (fun a => Short v a ∨ a.asPath.length > dist v) := by
  unfold Intf; split <;> simp_all

theorem sel_ne {v : Nat} (h : v ≠ 12) {r : Route} : Sel v r = Learned r (Short v) := by
  unfold Sel; split <;> simp_all

theorem isOrigin_iff {w : Nat} : IsOrigin w ↔ w = 12 := by
  unfold IsOrigin; split <;> simp_all

theorem learned_isBgp {r : Route} {P : BgpAttrs → Prop} (h : Learned r P) :
    r.isBgpRoute = true := by
  obtain ⟨_, hg, _, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem ownBgp_isBgp {r : Route} (h : OwnBgp r) : r.isBgpRoute = true := by
  obtain ⟨_, hg, _, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem learned_mono {r : Route} {P P' : BgpAttrs → Prop} (h : Learned r P)
    (hP : ∀ a, P a → P' a) : Learned r P' := by
  obtain ⟨h1, h2, h3, a, ha, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, a, ha, h4, h5, h6, h7, h8, h9, hP a h10⟩

/-- A router's selected route is in its interface. -/
theorem sel_intf {v : Nat} {r : Route} (h : Sel v r) : Intf v r := by
  by_cases hv : v = 12
  · subst hv; exact Or.inr h
  · rw [intf_ne hv]; rw [sel_ne hv] at h
    exact learned_mono h fun _ h => Or.inl h

theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  have hc := of_allRouters chk_host i
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hj, hn⟩, hu⟩ := hc
  rw [getElem!_pos snapshot.configs i.val hj] at hn hu
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hj]
  exact config_eq_of_hostname snapshot
    (config_mem_of_ofSnapshot (s := snapshot) (m := fun _ => true) i) hj hu hn

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  simpa using of_allRouters chk_index i

theorem states_eq (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states]

theorem getElem!_routers (i : Fin network.size) : network.routers[i.val]! = network.routers[i] :=
  getElem!_pos network.routers i.val i.isLt

/-- The link specs of router `i`'s sessions are in the table. -/
theorem mem_table (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (k : Nat) (hk : k = 0 ∨ (k = 2 ∧ l.sender = 12) ∨ (k = 1 ∧ dist i = dist l.sender + 1)) :
    ({ sender := l.sender, receiver := i.val, session := l.session, main := decide (k = 2),
       label := (k, l.sender, i.val) } : LinkSpec Label) ∈ table.links := by
  have hi : i.val < 20 := by have := i.isLt; have := size_eq; omega
  simp only [table, List.mem_flatMap, List.mem_range]
  refine ⟨i.val, hi, ?_⟩
  rw [getElem!_routers]
  have hl' : l ∈ network.routers[i].bgpLinks.toList := Array.mem_toList_iff.mpr hl
  rcases hk with rfl | ⟨rfl, hs⟩ | ⟨rfl, hd⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl', rfl⟩))
  · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨hl', by simp [hs]⟩
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨l, ?_, rfl⟩)
    exact List.mem_filter.mpr ⟨hl', by simp [hd]⟩

section
variable (hvc : ∀ l ∈ table.links, table.Vc l)
include hvc

/-- What a link keeps, for a BGP route. -/
theorem keep_triple (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Intf l.sender x) {a : BgpAttrs}
    (ha : x.bgp = some a) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i) l.session x) True
      (keepPost l.sender i l.session.remoteIp) (fun _ => True) :=
  hvc _ (mem_table i hl 0 (Or.inl rfl)) x (fun p hp => by cases hp; exact hn) ⟨hx, a, ha⟩

/-- What a link from `edge0_0` keeps, for a main-RIB route without BGP attributes. -/
theorem keep_main (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hs : l.sender = 12) {x : Route} (hn : x.network = FatTree.dst) (hx : Intf l.sender x)
    (hb : x.bgp = none) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot i) l.session x) True
      (keepPost l.sender i l.session.remoteIp) (fun _ => True) :=
  hvc _ (mem_table i hl 2 (Or.inr (Or.inl ⟨rfl, hs⟩))) x (fun p hp => by cases hp; exact hn)
    ⟨hx, hb⟩

/-- What a link along a shortest path delivers. -/
theorem deliver_triple (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) (hd : dist i = dist l.sender + 1)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Intf l.sender x) (hs : Sel l.sender x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i) l.session x) True
      (deliverPost i l.session.remoteIp) (fun _ => False) :=
  hvc _ (mem_table i hl 1 (Or.inr (Or.inr ⟨rfl, hd⟩))) x (fun p hp => by cases hp; exact hn)
    ⟨hx, hs⟩

/-- What a neighbor sends over a link fits any `Q` that follows from what the link keeps. -/
theorem send_fits (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {Q : Route → Prop}
    (hQ : ∀ z, Intf i z → From l.session.remoteIp z → (IsOrigin l.sender → Sel i z) → Q z)
    {x : Route} (hx : Intf l.sender x) (hin : InBlock blk x) :
    SendFitsP blk Q k l.session.reverse network.routers[i].config l.session x := by
  have hn : x.network = FatTree.dst := inBlock_iff.mp hin
  have hs : l.sender < network.size := by
    rcases Nat.lt_or_ge l.sender network.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hk
  have hkc : k.config = configAt snapshot l.sender := by
    have : network.routers[l.sender] = k := by
      rw [Array.getElem?_eq_getElem hs] at hk; exact Option.some.inj hk
    rw [← this]; exact cfg_eq ⟨l.sender, hs⟩
  rw [cfg_eq i]
  have hpost : ∀ o, keepPost l.sender i l.session.remoteIp o → ∀ z, o = some z → Q z :=
    fun o h z hz => let ⟨h1, h2, h3⟩ := h z hz; hQ z h1 h2 h3
  refine sendFitsP_of_main hkc ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a => exact triple_mono (keep_triple hvc i hl hn hx hb) hpost
  · intro hnb
    by_cases hw : l.sender = 12
    · rw [hw, intf_12] at hx
      rcases hx with ⟨hb, _, hg⟩ | hown
      · refine ⟨hg, triple_mono (keep_main hvc i hl hw hn ?_ hb) hpost⟩
        rw [hw, intf_12]; exact Or.inl ⟨hb, ‹_›, hg⟩
      · rw [ownBgp_isBgp hown] at hnb; cases hnb
    · rw [intf_ne hw] at hx
      rw [learned_isBgp hx] at hnb; cases hnb

end

end FatTree.Plain.K4.Sol
