import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib.Smt.AsPaths
import Std.Data.String.ToNat

/-!
# Valley-free paths from their rendering

The interfaces describe AS paths by their rendering, a string. A rendering made of decimal AS
numbers separated by single spaces is the rendering of one path only: the path of these ASes,
each a segment of its own (`path_eq_of_render`). So a route whose rendering is a given literal
has a known AS path, and whether it is valley-free at a router is a computation on the literal
and the topology (`vfCheckS`), with no route in it (`vf_of_render`).
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

/-! ## Decoding a rendering -/

theorem digit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) :
    c.isDigit = true := by
  have h' : c ∈ n.repr.toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem space_not_mem_repr (n : Nat) : ' ' ∉ (toString n).toList := by
  intro h
  have := digit_of_mem_repr h
  revert this; decide

theorem space_not_mem_intercalate {sep : String} (hsep : ' ' ∉ sep.toList) :
    ∀ {l : List String}, (∀ x ∈ l, ' ' ∉ x.toList) → ' ' ∉ (sep.intercalate l).toList
  | [], _ => by simp
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨h x (by simp), hsep⟩,
      space_not_mem_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

theorem space_not_mem_seg (s : AsSet) : ' ' ∉ s.toString.toList := by
  have hbody : ' ' ∉ (",".intercalate (s.asns.toList.map toString)).toList :=
    space_not_mem_intercalate (by decide) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact space_not_mem_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨by decide, hbody⟩, by decide⟩

theorem bracket_digit {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true :=
  digit_of_mem_repr h

theorem seg_eq_single {s : AsSet} {n : Nat} (h : s.toString = toString n) : s = AsSet.single n := by
  obtain ⟨⟨l⟩, conf⟩ := s
  unfold AsSet.toString at h
  split at h
  · rename_i hc hs
    simp only at hc hs
    match l, hs with
    | [a], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have : a = n := Nat.repr_inj.mp h
      subst this hc
      rfl
  · exact absurd (bracket_digit (n := n) (c := '{') (by rw [← h]; simp)) (by decide)
  · exact absurd (bracket_digit (n := n) (c := '(') (by rw [← h]; simp)) (by decide)
  · exact absurd (bracket_digit (n := n) (c := '[') (by rw [← h]; simp)) (by decide)

theorem segs_eq : ∀ {ps : List AsSet} {L : List Nat},
    ps.map AsSet.toString = L.map toString → ps = L.map AsSet.single
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, n :: L, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [seg_eq_single h.1, segs_eq h.2]
    rfl

/-- **Decoding.** A path that renders as decimal AS numbers separated by spaces is the path of
these ASes. -/
theorem path_eq_of_render {p : AsPath} {L : List Nat}
    (h : p.render = " ".intercalate (L.map toString)) : p.toList = L.map AsSet.single := by
  cases L with
  | nil =>
    have : p = #[] := (AsPath.render_eq_empty_iff p).mp (by simpa using h)
    subst this; rfl
  | cons n L =>
    have hsing : (" " : String) = String.singleton ' ' := by decide
    have h1 := String.toList_split_intercalate (c := ' ') (l := p.toList.map toString) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨s, _, rfl⟩ := hx
        exact space_not_mem_seg s)
    have h2 := String.toList_split_intercalate (c := ' ') (l := (n :: L).map toString) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨m, _, rfl⟩ := hx
        exact space_not_mem_repr m)
    have heq : (String.singleton ' ').intercalate (p.toList.map toString) =
        (String.singleton ' ').intercalate ((n :: L).map toString) := by
      rw [← hsing]; exact h
    rw [heq, h2] at h1
    have hsplit := h1.symm
    simp only [List.map_cons, reduceCtorEq, ↓reduceIte, List.map_eq_nil_iff] at hsplit
    split at hsplit
    · rename_i hp
      simp only [List.cons.injEq] at hsplit
      exact absurd hsplit.1.symm Nat.repr_ne_empty
    · exact segs_eq (L := n :: L) hsplit

/-! ## Up then down, by computation -/

/-- A list of tiers climbs then descends: checked over its split points. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of_utdB {l : List Nat} (h : utdB l = true) : UpThenDown l := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, hup, hdown⟩ := h
  exact ⟨_, _, (List.take_append_drop k l).symm, hup, hdown⟩

/-- The check that the path of the ASes `L` (from the neighbor back to the origin) is
valley-free at router `i`. -/
def vfCheck (i : Fin network.size) (L : List Nat) : Bool :=
  match L.reverse.mapM (FatTree.tierOfAs network), FatTree.tier (FatTree.hostOf network i) with
  | some ts, some t => utdB (ts ++ [t])
  | _, _ => false

theorem mapM_single {f : AsSet → Option Nat} {g : Nat → Option Nat}
    (hfg : ∀ a, f (AsSet.single a) = g a) :
    ∀ L : List Nat, (L.map AsSet.single).mapM f = L.mapM g
  | [] => rfl
  | a :: L => by simp only [List.map_cons, List.mapM_cons, hfg, mapM_single hfg L]

theorem vf_of_path (i : Fin network.size) (r : Route) (L : List Nat)
    (hp : r.asPath.toList = L.map AsSet.single) (hc : vfCheck i L = true) :
    FatTree.ValleyFree network i r := by
  unfold FatTree.ValleyFree FatTree.pathTiers
  rw [hp, ← List.map_reverse, mapM_single (g := FatTree.tierOfAs network) (fun _ => rfl)]
  unfold vfCheck at hc
  split at hc
  · rename_i ts t hts ht
    exact ⟨_, by simp [hts, ht], upThenDown_of_utdB hc⟩
  · cases hc

/-- The ASes of a rendering: the numbers between its spaces. -/
def decodeS (s : String) : List Nat :=
  if s = "" then [] else (s.splitOn " ").map String.toNat!

/-- The check that a route whose AS path renders as `s` is valley-free at router `i`: `s` is
the rendering of the ASes it decodes to, and their path is valley-free. -/
def vfCheckS (i : Fin network.size) (s : String) : Bool :=
  s == " ".intercalate ((decodeS s).map toString) && vfCheck i (decodeS s)

theorem vf_of_render (i : Fin network.size) (r : Route) (s : String)
    (hs : r.asPath.render = s) (hc : vfCheckS i s = true) : FatTree.ValleyFree network i r := by
  simp only [vfCheckS, Bool.and_eq_true, beq_iff_eq] at hc
  exact vf_of_path i r _ (path_eq_of_render (hs.trans hc.1)) hc.2

end FatTree.Irregular.K4.Trial
