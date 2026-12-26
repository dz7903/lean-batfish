import experiments.fattree.runs.trial.Defs

/-!
# What a BGP session carries keeps the receiver's interface

From the link tables' verification conditions (`tInv`, `tTen t`, proved by the solver with
`link_classes`), the `send` condition of `BgpBlockP` for every session of the network.
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree Std.WP

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

theorem mem_specsWith {N : Network} {lbls : Network → Nat → Nat → List Lbl} {v : Nat} {r : Router}
    (hr : N.routers[v]? = some r) {l : BgpLink} (hl : l ∈ r.bgpLinks) {lb : Lbl}
    (hlb : lb ∈ lbls N l.sender v) :
    { sender := l.sender, receiver := v, session := l.session, label := lb } ∈ specsWith N lbls := by
  have hv : v < N.size := by
    rcases Nat.lt_or_ge v N.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hr
  simp only [specsWith, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨v, hv, l, ?_, lb, hlb, rfl⟩
  simp [hr, hl]

/-- The kinds of links, by the tiers of their ends. -/
def kindOk (N : Network) (u v : Nat) : Bool :=
  match kindIn N u v with
  | .ca => tierIn N u == 2 && tierIn N v == 1
  | .ae => tierIn N u == 1 && tierIn N v == 0
  | .ac => tierIn N u == 1 && tierIn N v == 2
  | .ea => tierIn N u == 0 && tierIn N v == 1

theorem srcA_of {N : Network} {u v : Nat} (hk : kindOk N u v = true) {x : Route}
    (h : AOfIn N u x) : SrcA (kindIn N u v) x := by
  unfold kindOk at hk
  unfold AOfIn at h
  split at hk <;> rename_i heq <;> simp only [Bool.and_eq_true, beq_iff_eq] at hk <;>
    simp only [heq, SrcA] <;> rw [hk.1] at h <;> exact h

theorem triple_ok {x : EvalM (Option Route)} {Q : Option Route → Prop}
    (h : ∀ a, x = .ok a → Q a) : Triple x True Q (fun _ => True) := by
  cases hx : x with
  | ok a => exact Triple.iff.mpr fun _ => h a hx
  | error m => exact Triple.iff.mpr fun _ => trivial

/-- **The `send` condition** for the session `l` of router `r` (index `v`). -/
theorem send_ok {S : List Nat} {p : Prefix}
    (hinv : ∀ l ∈ tInv.links, tInv.Vc l)
    (hten : ∀ t, 1 ≤ t → t ≤ 8 → ∀ l ∈ (tTen t).links, (tTen t).Vc l)
    (hcfg : ∀ (i : Nat) (r : Router), network.routers[i]? = some r → r.config = configAt snapshot i)
    {v : Nat} {r : Router} (hr : network.routers[v]? = some r)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) (hk : kindOk network l.sender v = true)
    {k : Router} (hkr : network.routers[l.sender]? = some k) (x : Route)
    (hx : PIn network S l.sender x) (_ : InBlock (blk p) x) :
    SendFitsP (blk p) (PIn network S v) k l.session.reverse r.config l.session x := by
  have hA := srcA_of hk hx.1
  have hbgp : x.isBgpRoute = true := by
    revert hA
    cases kindIn network l.sender v <;> simp only [SrcA, ACore, AAggr, AEdge] <;>
      rintro ⟨hg, a, ha, -⟩ <;> simp [Route.isBgpRoute, ha, hg]
  have hck : k.config = configAt snapshot l.sender := hcfg _ _ hkr
  refine @sendFitsP_of_bgp (blk p) (PIn network S v) k (configAt snapshot l.sender) r.config l.session x hck hbgp ?_
  rw [hcfg _ _ hr]
  -- The attributes of the receiver's tier.
  have T1 : Triple (Smt.transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (Post (.inv (kindIn network l.sender v) (v % 10)) l.session.remoteIp) (fun _ => True) :=
    hinv _ (mem_specsWith (lbls := fun N u v => [.inv (kindIn N u v) (v % 10)]) hr hl
      (List.mem_singleton_self _)) x (by intro q hq; cases hq) hA
  apply triple_ok
  intro o ho
  show ∀ z, o = some z → _
  intro z hz
  subst hz
  have h1 := of_triple T1 ho
  have hten' : ∀ t, 1 ≤ t → t ≤ 8 → isDownIn network l.sender v = true →
      Ten t (decide (t ∈ S)) z := by
    intro t h1t h8t hd
    have T2 : Triple (Smt.transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x)
        True (Post (.ten (kindIn network l.sender v) t (decide (t ∈ S))) l.session.remoteIp)
        (fun _ => True) :=
      hten t h1t h8t _ (mem_specsWith
        (lbls := fun N u v => if isDownIn N u v then [.ten (kindIn N u v) t true,
          .ten (kindIn N u v) t false] else []) hr hl
        (lb := .ten (kindIn network l.sender v) t (decide (t ∈ S)))
        (by simp only [hd, ↓reduceIte]; cases decide (t ∈ S) <;> simp)) x
        (by intro q hq; cases hq) (hx.2 t h1t h8t)
    exact of_triple T2 ho z rfl
  unfold kindOk at hk
  revert h1
  split at hk <;> rename_i hkind <;> simp only [Bool.and_eq_true, beq_iff_eq] at hk <;>
    simp only [Post, hkind] <;> intro h1
  -- Core to aggregation, aggregation to edge: the tenants' communities are kept.
  · refine ⟨?_, fun t h1t h8t => hten' t h1t h8t (by simp [isDownIn, hk.1, hk.2])⟩
    simp only [AOfIn, hk.2]; exact h1 z rfl
  · refine ⟨?_, fun t h1t h8t => hten' t h1t h8t (by simp [isDownIn, hk.1, hk.2])⟩
    simp only [AOfIn, hk.2]; exact h1 z rfl
  -- Up-links carry nothing of the prefix.
  · exact (h1 z rfl).elim
  · exact (h1 z rfl).elim

end FatTree.Exits.K20.Sol
