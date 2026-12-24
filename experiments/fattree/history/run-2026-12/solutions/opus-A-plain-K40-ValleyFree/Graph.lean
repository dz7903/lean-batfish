import experiments.fattree.runs.trial.Checks

/-!
# Chains of sessions back to the origin, and why the shortest are valley-free
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model

variable {N : Network} {o : Nat} {D : Array Nat}

/-- An AS path that follows sessions from router `i` back to the origin `o`. -/
inductive Chain (N : Network) (o : Nat) : Nat → List AsSet → Prop
  | nil : Chain N o o []
  | cons {i : Nat} {p : List AsSet} (l : BgpLink) (hl : l ∈ (rt N i).bgpLinks) :
      Chain N o l.sender p → Chain N o i (AsSet.single (asn N l.sender) :: p)

structure LinkFacts (N : Network) (o : Nat) (D : Array Nat) (i : Nat) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ i
  ebgp : l.session.isEbgp = true
  localAs : l.session.localAs = asn N i
  remoteAs : l.session.remoteAs = asn N l.sender
  importPolicy : l.session.localEnd.af.importPolicy = none
  addPath : l.session.reverse.additionalPaths = false
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  allow : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  comm1 : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  comm2 : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  inactive : l.session.reverse.advertiseInactive = true
  rib : (rt N l.sender).config.exportBgpFromBgpRib = true
  exp : exportOkB (rt N l.sender).config l.session.reverse.localEnd.af.exportPolicy = true
  covers : coversB (rt N i) l.session.remoteIp = true
  hdist : dist D i ≤ dist D l.sender + 1
  vf : dist D l.sender + 1 = dist D i →
    (up N o i = true → up N o l.sender = true ∧ tierN N l.sender ≤ tierN N i) ∧
    (up N o i = false → up N o l.sender = true ∨ tierN N i ≤ tierN N l.sender)

theorem linkFacts {i : Nat} {l : BgpLink} (h : linkB N o D i l = true) : LinkFacts N o D i l := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true', Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h19⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_⟩
  intro hd
  simp only [hd, ite_true] at h19
  constructor
  · intro hu; simp only [hu, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h19; exact h19
  · intro hu
    simp only [hu, Bool.false_eq_true, ite_false, Bool.or_eq_true, decide_eq_true_eq] at h19
    exact h19


/-- The facts about the links of every router. -/
def AllLinks (N : Network) (o : Nat) (D : Array Nat) : Prop :=
  ∀ i, i < N.size → ∀ l ∈ (rt N i).bgpLinks, LinkFacts N o D i l

theorem chain_len (hL : AllLinks N o D) (h0 : dist D o = 0) {i : Nat} {p : List AsSet}
    (h : Chain N o i p) (hi : i < N.size) : dist D i ≤ p.length := by
  induction h with
  | nil => simp [h0]
  | cons l hl _ ih =>
    have f := hL _ hi l hl
    have := ih f.lt
    simp only [List.length_cons]
    have := f.hdist
    omega

theorem chain_nodes (hL : AllLinks N o D) (h0 : dist D o = 0) {i : Nat} {p : List AsSet}
    (h : Chain N o i p) (hi : i < N.size) (hlen : p.length ≤ dist D i) :
    ∀ s ∈ p, ∃ u, u < N.size ∧ s = AsSet.single (asn N u) ∧ dist D u < dist D i := by
  induction h with
  | nil => simp
  | cons l hl hc ih =>
    have f := hL _ hi l hl
    have h1 := chain_len hL h0 hc f.lt
    have h2 := f.hdist
    simp only [List.length_cons] at hlen
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨l.sender, f.lt, rfl, by omega⟩
    · obtain ⟨u, hu, hsu, hd⟩ := ih f.lt (by omega) s hs
      exact ⟨u, hu, hsu, by omega⟩

theorem chain_origin {i : Nat} {p : List AsSet} (h : Chain N o i p) (hi : i ≠ o) :
    AsSet.single (asn N o) ∈ p := by
  induction h with
  | nil => exact absurd rfl hi
  | cons l hl hc ih =>
    by_cases hs : l.sender = o
    · rw [hs]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hs)

/-- The tier of one AS-path segment, as `pathTiers` computes it. -/
def segTier (N : Network) (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tierOfAs N a
  | _, _ => none

/-- Up, then down, with the last element as a bound. -/
def Phase (N : Network) (o : Nat) (i : Nat) (L : List Nat) : Prop :=
  (up N o i = true → L.Pairwise (· ≤ ·) ∧ ∀ x ∈ L, x ≤ tierN N i) ∧
  (up N o i = false → ∃ u w, L = u ++ w ∧ u.Pairwise (· ≤ ·) ∧ w.Pairwise (· ≥ ·) ∧
    ∀ x ∈ w, tierN N i ≤ x)

theorem chain_vf (hL : AllLinks N o D) (h0 : dist D o = 0) (hup : up N o o = true)
    (htier : ∀ u, u < N.size → tierOfAs N (asn N u) = some (tierN N u))
    {i : Nat} {p : List AsSet} (h : Chain N o i p) (hi : i < N.size) (hlen : p.length = dist D i) :
    ∃ L, p.reverse.mapM (segTier N) = some L ∧ Phase N o i (L ++ [tierN N i]) := by
  induction h with
  | nil =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro _; simp
    · intro h; rw [hup] at h; cases h
  | @cons i p l hl hc ih =>
    have f := hL _ hi l hl
    have h1 := chain_len hL h0 hc f.lt
    have h2 := f.hdist
    simp only [List.length_cons] at hlen
    have hd : dist D l.sender + 1 = dist D i := by omega
    obtain ⟨L, hL', hph⟩ := ih f.lt (by omega)
    refine ⟨L ++ [tierN N l.sender], ?_, ?_⟩
    · simp only [List.reverse_cons, List.mapM_append, hL']
      simp [segTier, AsSet.single, htier _ f.lt]
    · have hv := f.vf hd
      obtain ⟨hph1, hph2⟩ := hph
      cases hu : up N o i with
      | true =>
        obtain ⟨hk, hle⟩ := hv.1 hu
        obtain ⟨hpw, hall⟩ := hph1 hk
        refine ⟨fun _ => ⟨?_, ?_⟩, fun h => Bool.noConfusion (hu.symm.trans h)⟩
        · rw [List.pairwise_append]
          refine ⟨hpw, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact Nat.le_trans (hall a ha) hle
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact Nat.le_trans (hall x hx) hle
          · simp only [List.mem_singleton] at hx; omega
      | false =>
        refine ⟨fun h => Bool.noConfusion (hu.symm.trans h), fun _ => ?_⟩
        rcases hv.2 hu with hk | hle
        · obtain ⟨hpw, _⟩ := hph1 hk
          exact ⟨L ++ [tierN N l.sender], [tierN N i], rfl, hpw, by simp, by simp⟩
        · cases hk : up N o l.sender with
          | true =>
            obtain ⟨hpw, _⟩ := hph1 hk
            exact ⟨L ++ [tierN N l.sender], [tierN N i], rfl, hpw, by simp, by simp⟩
          | false =>
            obtain ⟨u, w, huw, hu1, hw1, hw2⟩ := hph2 hk
            refine ⟨u, w ++ [tierN N i], by rw [huw]; simp, hu1, ?_, ?_⟩
            · rw [List.pairwise_append]
              refine ⟨hw1, by simp, ?_⟩
              intro a ha b hb
              simp only [List.mem_singleton] at hb
              subst hb
              exact Nat.le_trans hle (hw2 a ha)
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact Nat.le_trans hle (hw2 x hx)
              · simp only [List.mem_singleton] at hx; omega

theorem upThenDown_of_phase {i : Nat} {L : List Nat} (h : Phase N o i L) : UpThenDown L := by
  cases hu : up N o i with
  | true => exact ⟨L, [], by simp, (h.1 hu).1, by simp⟩
  | false =>
    obtain ⟨u, w, huw, hu1, hw1, _⟩ := h.2 hu
    exact ⟨u, w, huw, hu1, hw1⟩

end FatTree.VF
