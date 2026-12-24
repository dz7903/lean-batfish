import experiments.fattree.runs.trial.Update
import Std.Data.HashMap

/-!
# Link-disjoint paths from `edge0_0` to every edge router

`pathOf i m` is the `m`-th path (`m < 20`) from `edge0_0` to edge router `i`, as a list of
routers: through `aggr0_m`, and, for an edge router of another pod `p`, through `core(20m)`
and `aggr<p>_m`. `hit i a b` is the path to `i` that uses the link between `a` and `b`, if any;
the check `edgeB` says every link of path `m` is a link of path `m` only.
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] network

def hostMap : Std.HashMap String Nat :=
  network.routers.foldl (init := ({}, 0)) (fun (m, i) r =>
    (m.insert r.config.hostname i, i + 1)) |>.1

def hostIdx (h : String) : Nat := hostMap.getD h network.size

/-- The index of `edge0_0`. -/
def oN : Nat := hostIdx "edge0_0"

/-- The pod and position of an edge router, from its hostname. -/
def edgePos (h : String) : Nat × Nat :=
  match h.splitOn "_" with
  | [a, b] => ((String.ofList (a.toList.drop 4)).toNat!, b.toNat!)
  | _ => (0, 0)

def hostName (i : Nat) : String := (network.routers[i]?.map (·.config.hostname)).getD ""

def pathOf (i m : Nat) : List Nat :=
  let (p, x) := edgePos (hostName i)
  if p == 0 then
    if x == 0 then [oN] else [oN, hostIdx s!"aggr0_{m}", i]
  else [oN, hostIdx s!"aggr0_{m}", hostIdx s!"core{20 * m}", hostIdx s!"aggr{p}_{m}", i]

/-- The links of a path. -/
def links : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: links (b :: rest)
  | _ => []

def linkIn (P : List Nat) (a b : Nat) : Bool :=
  (links P).any fun (u, v) => (u == a && v == b) || (u == b && v == a)

/-- The path to `i` that uses the link between `a` and `b`. -/
def hit (i a b : Nat) : Option Nat := (List.range 20).find? fun m => linkIn (pathOf i m) a b

def goodLinkN (u v : Nat) : Bool :=
  if h : u < network.size ∧ v < network.size then goodLink ⟨u, h.1⟩ ⟨v, h.2⟩ else false

/-- The check on edge router `i`. -/
def edgeB (i : Nat) : Bool :=
  (List.range 20).all fun m =>
    let P := pathOf i m
    P.head? == some oN && P.getLast? == some i &&
      (links P).all fun (u, v) => goodLinkN u v && hit i u v == some m && hit i v u == some m

/-! ## Pigeonhole -/

theorem le_length_of_all_mem : ∀ (n : Nat) (L : List Nat), (∀ m < n, m ∈ L) → n ≤ L.length := by
  intro n
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro L h
    have hn : n ∈ L := h n (Nat.lt_succ_self n)
    have := ih (L.erase n) fun m hm => (List.mem_erase_of_ne (by omega)).mpr (h m (by omega))
    rw [List.length_erase_of_mem hn] at this
    have : 0 < L.length := List.length_pos_of_mem hn
    omega

/-- With at most 19 failed links, some path to `i` has no failed link. -/
theorem surviving_path (i : Nat) (F : List (Nat × Nat)) (hF : F.length ≤ 19) :
    ∃ m < 20, ∀ f ∈ F, hit i f.1 f.2 ≠ some m := by
  let L := F.filterMap fun f => hit i f.1 f.2
  have hL : L.length ≤ 19 := Nat.le_trans (List.length_filterMap_le _ _) hF
  have : ∃ m < 20, m ∉ L := by
    apply Classical.byContradiction
    intro hne
    have hall : ∀ m < 20, m ∈ L := fun m hm =>
      Classical.byContradiction fun hm' => hne ⟨m, hm, hm'⟩
    have := le_length_of_all_mem 20 L hall
    omega
  obtain ⟨m, hm, hmL⟩ := this
  refine ⟨m, hm, fun f hf hfm => hmL ?_⟩
  exact List.mem_filterMap.mpr ⟨f, hf, hfm⟩

end FatTree.Guarded.K40.Trial
