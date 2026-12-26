import experiments.fattree.runs.trial.Runs

/-! # The property, from the checks -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-! ## Witnesses: paths from the WAN down to an edge router -/

/-- `(j, c)`: the aggregation router `j` passes the tenants' routes to edge router `i`, and gets
them from core `c`, whose WAN sessions let them in. -/
def witOkB (N : Network) (i : Nat) (S : List Nat) (w : Nat × Nat) : Bool :=
  match N.routers[i]?, N.routers[w.1]?, N.routers[w.2]? with
  | some r, some ra, some rc =>
    roleOf rc == 2 &&
    r.bgpLinks.any (fun l => l.sender == w.1 && linkOpenB N r l S) &&
    ra.bgpLinks.any (fun l => l.sender == w.2 && linkOpenB N ra l S) &&
    rc.externalPeers.all (fun e => wanOpenB rc e S)
  | _, _, _ => false

def coreOkB (N : Network) (S : List Nat) (ra : Router) (lc : BgpLink) : Bool :=
  match N.routers[lc.sender]? with
  | some rc => roleOf rc == 2 && linkOpenB N ra lc S && rc.externalPeers.all (fun e => wanOpenB rc e S)
  | none => false

def witnesses (N : Network) (i : Nat) (S : List Nat) : List (Nat × Nat) :=
  match N.routers[i]? with
  | none => []
  | some r => r.bgpLinks.toList.filterMap fun l =>
      if linkOpenB N r l S then
        match N.routers[l.sender]? with
        | some ra => (ra.bgpLinks.toList.find? (coreOkB N S ra)).map fun lc => (l.sender, lc.sender)
        | none => none
      else none

def wsOkB (i : Nat) (ws : List (Nat × Nat)) : Bool :=
  decide (8 ≤ ws.length) && decide ws.Nodup &&
  ws.all (fun w1 => w1.1 != i && w1.2 != i && ws.all (fun w2 =>
    (w1.1 != w2.1 || w1 == w2) && (w1.2 != w2.2 || w1 == w2) && w1.1 != w2.2))

def edgeLiveB (N : Network) (i : Nat) (S : List Nat) : Bool :=
  let ws := witnesses N i S
  wsOkB i ws && ws.all (witOkB N i S)

def liveCheck (N : Network) : Bool :=
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => if roleOf r == 0 then tenantSets.all (edgeLiveB N i) else true
    | none => true

def selfCheck (N : Network) : Bool :=
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => r.bgpLinks.all (·.sender != i)
    | none => true

/-! ## The tenant sets -/

theorem norm_tenants (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    ∃ S' ∈ tenantSets, ∀ t, t ∈ S ↔ t ∈ S' := by
  have key0 : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, 1 ≤ a → 1 ≤ b →
      (if a = b then [a] else [min a b, max a b]) ∈ tenantSets := by decide
  have key : ∀ a, a < 9 → ∀ b, b < 9 → 1 ≤ a → 1 ≤ b →
      (if a = b then [a] else [min a b, max a b]) ∈ tenantSets :=
    fun a ha b hb => key0 a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
  match S, hne, h2 with
  | [a], _, _ =>
    have ha := hS a (by simp)
    refine ⟨[a], ?_, fun t => Iff.rfl⟩
    have := key a (by omega) a (by omega) ha.1 ha.1
    simpa using this
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    refine ⟨_, key a (by omega) b (by omega) ha.1 hb.1, fun t => ?_⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ite_false, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h) <;> omega
      · rintro (h | h) <;> omega


/-! ## The checks, unpacked -/

theorem witOk_sound {N : Network} {i : Nat} {S : List Nat} {w : Nat × Nat} (h : witOkB N i S w = true) :
    ∃ r ra rc, N.routers[i]? = some r ∧ N.routers[w.1]? = some ra ∧ N.routers[w.2]? = some rc ∧
      roleOf rc = 2 ∧ (∃ l ∈ r.bgpLinks, l.sender = w.1 ∧ linkOpenB N r l S = true) ∧
      (∃ l ∈ ra.bgpLinks, l.sender = w.2 ∧ linkOpenB N ra l S = true) ∧
      ∀ e ∈ rc.externalPeers, wanOpenB rc e S = true := by
  unfold witOkB at h
  split at h
  · rename_i r ra rc h1 h2 h3
    simp only [Bool.and_eq_true, beq_iff_eq, Array.any_eq_true', Array.all_eq_true'] at h
    obtain ⟨⟨⟨hrole, ⟨l, hl, hl1, hl2⟩⟩, ⟨l', hl', hl1', hl2'⟩⟩, hw⟩ := h
    exact ⟨r, ra, rc, h1, h2, h3, hrole, ⟨l, hl, hl1, hl2⟩, ⟨l', hl', hl1', hl2'⟩, hw⟩
  · cases h

structure WsOk (i : Nat) (ws : List (Nat × Nat)) : Prop where
  len : 8 ≤ ws.length
  nodup : ws.Nodup
  ne : ∀ w ∈ ws, w.1 ≠ i ∧ w.2 ≠ i
  inj1 : ∀ w1 ∈ ws, ∀ w2 ∈ ws, w1.1 = w2.1 → w1 = w2
  inj2 : ∀ w1 ∈ ws, ∀ w2 ∈ ws, w1.2 = w2.2 → w1 = w2
  cross : ∀ w1 ∈ ws, ∀ w2 ∈ ws, w1.1 ≠ w2.2

theorem wsOk_sound {i : Nat} {ws : List (Nat × Nat)} (h : wsOkB i ws = true) : WsOk i ws := by
  simp only [wsOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hnd⟩, hall⟩ := h
  refine ⟨hlen, hnd, fun w hw => (hall w hw).1, ?_, ?_, ?_⟩
  · intro w1 h1 w2 h2 he
    rcases ((hall w1 h1).2 w2 h2).1.1 with h | h
    · exact absurd he h
    · exact h
  · intro w1 h1 w2 h2 he
    rcases ((hall w1 h1).2 w2 h2).1.2 with h | h
    · exact absurd he h
    · exact h
  · intro w1 h1 w2 h2
    exact ((hall w1 h1).2 w2 h2).2

theorem liveCheck_at {N : Network} (h : liveCheck N = true) (i : Fin N.size)
    (hr : roleOf N.routers[i] = 0) : ∀ S ∈ tenantSets, edgeLiveB N i S = true := by
  simp only [liveCheck, List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  have hr' : roleOf N.routers[i.val] = 0 := hr
  simp only [Array.getElem?_eq_getElem i.isLt, hr', beq_self_eq_true, ite_true, List.all_eq_true] at this
  exact this

theorem selfCheck_at {N : Network} (h : selfCheck N = true) (i : Fin N.size) :
    ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val := by
  simp only [selfCheck, List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  simp only [Array.getElem?_eq_getElem i.isLt, Array.all_eq_true', bne_iff_ne, ne_eq] at this
  exact this

theorem mem_bothWays {N : Network} {F : List (Fin N.size × Fin N.size)} {x y : Fin N.size}
    (h : (x, y) ∈ bothWays N F) : ∃ u v, (u, v) ∈ F ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  unfold bothWays at h
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨⟨u, v⟩, huv, h⟩ := h
  exact ⟨u, v, huv, h⟩

theorem self_not_mem {N : Network} {F : List (Fin N.size × Fin N.size)}
    (hF : ∀ l ∈ F, Link N l.1 l.2) (hself : selfCheck N = true) (i : Fin N.size) :
    (i, i) ∉ bothWays N F := by
  intro h
  obtain ⟨u, v, huv, h⟩ := mem_bothWays h
  have hl := hF _ huv
  simp only [Link] at hl
  obtain ⟨l, hl, hs⟩ := hl
  have hne := selfCheck_at hself u l hl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne hs

theorem roleOf_eq_some {r : Router} {t : Nat} (h : roleOf r = t) (ht : t ≠ 3) :
    tier r.config.hostname = some t := by
  unfold roleOf at h
  cases hh : tier r.config.hostname with
  | none => rw [hh] at h; simp at h; omega
  | some v => rw [hh] at h; simp at h; rw [h]

theorem roleOf_of_some {r : Router} {t : Nat} (h : tier r.config.hostname = some t) : roleOf r = t := by
  unfold roleOf; rw [h]; rfl

/-- Finitely many routers each eventually satisfy `Q`: together from some time on. -/
theorem eventually_all {n : Nat} (P : Fin n → Prop) (Q : Fin n → Nat → Prop)
    (h : ∀ i, P i → ∃ T, ∀ t, T ≤ t → Q i t) : ∃ T, ∀ i, P i → ∀ t, T ≤ t → Q i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ i ∈ l, P i → ∀ t, T ≤ t → Q i t := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons i rest ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases hp : P i
      · obtain ⟨Ti, hTi⟩ := h i hp
        refine ⟨max T Ti, fun j hj hpj t ht => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hTi t (by omega)
        · exact hT j hj hpj t (by omega)
      · refine ⟨T, fun j hj hpj t ht => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd hpj hp
        · exact hT j hj hpj t ht
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun i hp t ht => hT i (List.mem_finRange i) hp t ht⟩

end FatTreeProof
