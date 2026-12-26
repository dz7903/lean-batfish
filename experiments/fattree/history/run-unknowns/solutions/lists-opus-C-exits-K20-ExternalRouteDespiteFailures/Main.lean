import experiments.fattree.runs.trial.Defs2

/-!
# The CB-graph proof, given the links' and the WAN's verification conditions

`LinksOk` and `WanOk` are the conditions the SMT solver proves (`Tbl*.lean`, `Wan.lean`).
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Smt Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

def tblOf (keep : Lbl → Bool) : LinkTable Lbl :=
  { net := none, cfg := configAt snapshot, links := specs keep, Pre := Pre, Post := Post, Err := Err }

structure LinksOk : Prop where
  bits : ∀ t, 1 ≤ t → t ≤ 8 → ∀ b, ∀ l ∈ specs (keepBits t b), (tblOf (keepBits t b)).Vc l
  path : ∀ (v : Fin network.size) (l : BgpLink), l ∈ network.routers[v].bgpLinks →
    isDown l.sender v.val = true → role l.sender = 2 → ∀ r, Rt CoreA r →
    Triple (LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session r) True
      (fun o => ∀ z, o = some z → Rt (fun a => ∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false) z)
      (fun _ => True)
  del : ∀ l ∈ specs keepDel, (tblOf keepDel).Vc l
  up : ∀ l ∈ specs keepUp, (tblOf keepUp).Vc l

structure WanOk : Prop where
  wan : ∀ (c : Fin network.size) ip s, (ip, s) ∈ network.routers[c].externalPeers → ∀ bs x,
    Rt (MenuA bs s.localAs) x → x.nextHop = .ip ip →
    (bs 1 || bs 2 || bs 3 || bs 4 || bs 5 || bs 6 || bs 7 || bs 8) = true →
    fabricList.permits x.network = false →
    Triple (Bgp.importRoute (configAt snapshot c) s x) True (WanPost bs ip) (fun _ => False)

/-! ## Interfaces -/

/-- The interface of router `i`, for the tenant bits `bs`. -/
def Intf (bs : Nat → Bool) (i : Nat) (r : Route) : Prop :=
  Rt (fun a => (if i < 200 then AggrA a else if i < 300 then CoreN a else EdgeA a) ∧ TenL bs a) r

/-- What the WAN may announce in the block: anything in order. -/
def Menu (bs : Nat → Bool) (_ : Nat) (ip : Ip) (x : Route) : Prop :=
  Rt (fun a => a.communities.contains (.standard 4260036609) = false ∧
    a.communities.contains (.standard 4259840001) = false ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    (∀ y, 4200000000 ≤ y → Bgp.AsPath.containsAs a.asPath y = false) ∧ TenL bs a) x ∧
  x.nextHop = .ip ip ∧ fabricList.permits x.network = false

theorem triple_intro {α : Type} {x : EvalM α} {Q : α → Prop} (h : ∀ a, x = .ok a → Q a) :
    Triple x True Q (fun _ => True) := by
  cases hx : x with
  | ok a => exact Triple.iff.mpr fun _ => h a hx
  | error e => exact Triple.iff.mpr fun _ => trivial

theorem of_tripleE {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) {a : α} (h : x = .ok a) : Q a := by
  have := (Triple.iff.mp ht) trivial
  subst h
  exact this

theorem mem_specs {keep : Lbl → Bool} (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {lb : Lbl} (hlb : lb ∈ labelsOf v.val l)
    (hk : keep lb = true) :
    ({ sender := l.sender, receiver := v.val, session := l.session, label := lb } : LinkSpec Lbl)
      ∈ specs keep := by
  unfold specs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr (lt500 v), ?_⟩
  rw [getElem!_fin]
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  exact List.mem_filterMap.mpr ⟨lb, hlb, by simp [hk]⟩

theorem edgeASes_ge : ∀ e ∈ edgeASes, 4200000000 ≤ e := by decide
theorem aggrASes_ge : ∀ e ∈ aggrASes, 4200000000 ≤ e := by decide

theorem tenL_bit {bs : Nat → Bool} {a : BgpAttrs} (h : TenL bs a) {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    a.communities.contains (cTen t) = bs t := by
  obtain ⟨h1', h2, h3, h4, h5, h6, h7, h8'⟩ := h
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  all_goals first | omega | assumption

theorem Rt_mono {Q R : BgpAttrs → Prop} {r : Route} (h : Rt Q r) (hQR : ∀ a, Q a → R a) : Rt R r :=
  ⟨h.1, h.2.1, h.2.2.elim fun a ha => ⟨a, ha.1, hQR a ha.2⟩⟩

theorem Rt_and {Q R : BgpAttrs → Prop} {r : Route} (h : Rt Q r) (h' : Rt R r) : Rt (fun a => Q a ∧ R a) r := by
  obtain ⟨h1, h2, a, ha, hq⟩ := h
  obtain ⟨_, _, a', ha', hr⟩ := h'
  rw [ha] at ha'; cases ha'
  exact ⟨h1, h2, a, ha, hq, hr⟩

theorem Rt_bits {bs : Nat → Bool} {Q : BgpAttrs → Prop} {r : Route}
    (h : ∀ t, 1 ≤ t → t ≤ 8 → Rt (fun a => Q a ∧ a.communities.contains (cTen t) = bs t) r) :
    Rt (fun a => Q a ∧ TenL bs a) r := by
  obtain ⟨h1, h2, a, ha, hq, -⟩ := h 1 (by omega) (by omega)
  refine ⟨h1, h2, a, ha, hq, ?_⟩
  have g : ∀ t, 1 ≤ t → t ≤ 8 → a.communities.contains (cTen t) = bs t := by
    intro t h1 h8
    obtain ⟨_, _, a', ha', _, hb⟩ := h t h1 h8
    rw [ha] at ha'; cases ha'; exact hb
  exact ⟨g 1 (by omega) (by omega), g 2 (by omega) (by omega), g 3 (by omega) (by omega),
    g 4 (by omega) (by omega), g 5 (by omega) (by omega), g 6 (by omega) (by omega),
    g 7 (by omega) (by omega), g 8 (by omega) (by omega)⟩

theorem mem_bits_label {v : Nat} {l : BgpLink} (hd : isDown l.sender v = true) {t : Nat} (h1 : 1 ≤ t)
    (h8 : t ≤ 8) (b : Bool) : Lbl.bits (role l.sender == 2) t b ∈ labelsOf v l := by
  simp only [labelsOf, hd, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩))
  have : t - 1 + 1 = t := by omega
  cases b <;> simp [this]

theorem role2 {u : Nat} : role u = 2 ↔ 200 ≤ u ∧ u < 300 := by
  unfold role; by_cases h1 : u < 200 <;> by_cases h2 : u < 300 <;> simp [h1, h2] <;> omega
theorem role1 {u : Nat} : role u = 1 ↔ u < 200 := by
  unfold role; by_cases h1 : u < 200 <;> by_cases h2 : u < 300 <;> simp [h1, h2] <;> omega
theorem role0 {u : Nat} : role u = 0 ↔ 300 ≤ u := by
  unfold role; by_cases h1 : u < 200 <;> by_cases h2 : u < 300 <;> simp [h1, h2] <;> omega

theorem xfer_false : xfer false = LeanBatfish.Smt.transfer := rfl

/-- What a link carries of a route in the sender's interface is in the receiver's. -/
theorem send_vc (hL : LinksOk) (bs : Nat → Bool) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (x : Route) (hx : Intf bs l.sender x) (o : Option Route)
    (ho : LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session x = .ok o)
    (z : Route) (hz : o = some z) : Intf bs v.val z := by
  have hlk := of_allR links_ok v
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hlk
  obtain ⟨⟨⟨⟨hs500, hsv⟩, hadd⟩, hgen⟩, hrole⟩ := hlk l hl
  have hv := lt500 v
  by_cases hd : isDown l.sender v.val = true
  · have hbit : ∀ t, 1 ≤ t → t ≤ 8 → ∀ b, Pre (.bits (role l.sender == 2) t b) x →
        Post (.bits (role l.sender == 2) t b) l.session.remoteIp o := by
      intro t h1 h8 b hpre
      have hm := mem_specs (keep := keepBits t b) v hl (mem_bits_label hd h1 h8 b) (by simp [keepBits])
      have hvc := hL.bits t h1 h8 b _ hm x (fun _ h => nomatch h) hpre
      exact of_tripleE hvc (by simpa [tblOf, xfer_false] using ho)
    simp only [isDown, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, role2, role1, role0] at hd
    simp only [Intf] at hx ⊢
    rcases hd with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · -- from a core to an aggregation router
      have hu1 : ¬ l.sender < 200 := by omega
      have hu2 : l.sender < 300 := hu.2
      have hv1 : v.val < 200 := hw
      have hc : (role l.sender == 2) = true := by simp [role2.mpr hu]
      simp only [hu1, hu2, hv1, ↓reduceIte] at hx ⊢
      have hpath : Rt (fun a => ∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false) z := by
        have hvc := hL.path v l hl (by simp [isDown, role2.mpr hu, role1.mpr hv1]) (role2.mpr hu) x
          (Rt_mono hx fun a ha => ha.1.1)
        exact (of_tripleE hvc ho) z hz
      have hb : ∀ t, 1 ≤ t → t ≤ 8 → Rt (fun a => AggrB a ∧ a.communities.contains (cTen t) = bs t) z := by
        intro t h1 h8
        have := hbit t h1 h8 (bs t) (by
          rw [hc]; exact Rt_mono hx fun a ha => ⟨⟨ha.1.1.1, ha.1.1.2.1, ha.1.1.2.2.1, ha.1.1.2.2.2.1⟩, tenL_bit ha.2 h1 h8⟩)
        rw [hc] at this
        exact this z hz
      have := Rt_and (Rt_bits hb) hpath
      exact Rt_mono this fun a ha => ⟨⟨ha.1.1, ha.2⟩, ha.1.2⟩
    · -- from an aggregation router to an edge router
      have hu1 : l.sender < 200 := hu
      have hv1 : ¬ v.val < 200 := by omega
      have hv2 : ¬ v.val < 300 := by omega
      have hc : (role l.sender == 2) = false := by simp [role1.mpr hu1]
      simp only [hu1, hv1, hv2, ↓reduceIte] at hx ⊢
      have hb : ∀ t, 1 ≤ t → t ≤ 8 → Rt (fun a => EdgeA a ∧ a.communities.contains (cTen t) = bs t) z := by
        intro t h1 h8
        have := hbit t h1 h8 (bs t) (by
          rw [hc]; exact Rt_mono hx fun a ha => ⟨ha.1.1, tenL_bit ha.2 h1 h8⟩)
        rw [hc] at this
        exact this z hz
      exact Rt_bits hb
  · -- upward: nothing that has gone down crosses
    have hm := mem_specs (keep := keepUp) v hl (lb := .up) (by simp [labelsOf, hd]) (by simp [keepUp])
    have hpre : Pre .up x := by
      have hnc : ¬ (200 ≤ l.sender ∧ l.sender < 300) := by
        intro ⟨h1, h2⟩
        apply hd
        have hr : role l.sender = 2 := role2.mpr ⟨h1, h2⟩
        have := hrole.resolve_left (by simp [hr])
        simp [isDown, hr, this]
      simp only [Intf] at hx
      refine Rt_mono hx fun a ha => ?_
      by_cases h1 : l.sender < 200
      · simp only [h1, ↓reduceIte] at ha; exact ha.1.1.2.1
      · by_cases h2 : l.sender < 300
        · exact absurd ⟨by omega, h2⟩ hnc
        · simp only [h1, h2, ↓reduceIte] at ha; exact ha.1.2
    have hvc := hL.up _ hm x (fun _ h => nomatch h) hpre
    exact ((of_tripleE hvc (by simpa [tblOf, xfer_false] using ho)) z hz).elim

end FatTree.Exits.K20.Trial
