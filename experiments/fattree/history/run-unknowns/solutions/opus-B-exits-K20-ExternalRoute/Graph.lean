import experiments.fattree.runs.trial.Live

/-!
# The converges-before graph

For a network that passes the checks: two predicates per router, its next hops resolve (`conn`)
and it selects a route for the prefix (`sel`). CB-roots: every router reaches `conn` in every
update; a core whose next hops resolve reaches `have` from the WAN. CB-edges: over each live
link, down from a core to an aggregation router or from an aggregation router to an edge
router, a router whose next hops resolve reaches `have` once its neighbor has it. Every edge
router's `have` is connected to the roots (`chainOk`), and with the invariant it gives the
requirement.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

/-- The converged predicates of a router. -/
inductive Idx
  | conn
  | sel
  deriving DecidableEq

variable {N : Network}

/-- The converged predicate `i` of router `v`. -/
def Qi (N : Network) (p : Prefix) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn => Qc N v
  | .sel => Qh p

/-- The CB-roots. -/
def roots (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    ((List.finRange N.size).filter (fun (v : Fin N.size) => tierOf N v.val == 2)).map
      (fun v => { router := v, own := [.conn], concl := .sel })

/-- The CB-edge over link `l` into router `v`. -/
def edgeOf (N : Network) (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Idx) :=
  if h : l.sender < N.size then
    some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
  else none

/-- The CB-edges: the live links. -/
def edges (N : Network) (S : List Nat) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    (N.routers[v].bgpLinks.toList.filter (linkLive N S v)).filterMap (edgeOf N v)

theorem mem_edges {S : List Nat} {e : Edge N.size Idx} (he : e ∈ edges N S) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, linkLive N S v l = true ∧
      ∃ h : l.sender < N.size, e = Edge.mk ⟨l.sender, h⟩ .sel v [.conn] .sel := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
    Array.mem_toList_iff] at he
  obtain ⟨v, -, l, ⟨hl, hlive⟩, hel⟩ := he
  unfold edgeOf at hel
  split at hel
  · rename_i h
    simp only [Option.some.injEq] at hel
    exact ⟨v, l, hl, hlive, h, hel.symm⟩
  · cases hel

theorem edge_mem {S : List Nat} {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hlive : linkLive N S v l = true) (h : l.sender < N.size) :
    (Edge.mk ⟨l.sender, h⟩ .sel v [.conn] .sel : Edge N.size Idx) ∈ edges N S := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_filter, Array.mem_toList_iff]
  exact ⟨v, List.mem_finRange v, l, ⟨hl, hlive⟩, by simp [edgeOf, h]⟩

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def graph (N : Network) (p : Prefix) (S : List Nat) (hp : External p) (hr : routersOk N = true)
    (hS : SFacts N S) (hc2 : N.stepCheck2 = true) :
    SystemCBGraph N.system (Announced N p S []) Idx ({} : RouterState) where
  Inv v := Inv N p S v.val
  Q := Qi N p
  roots := roots N
  edges := edges N S
  edge_ne e he := by
    obtain ⟨v, l, hl, -, h, rfl⟩ := mem_edges he
    have hlo := linkFacts ((routerFacts_of hr v.isLt).links l (by rw [rt v]; exact hl))
    intro heq
    exact hlo.ne (congrArg Fin.val heq)
  inv_empty v := inv_empty p S v.val
  inv_update v Y x hadm hY := inv_update hp hr hS v Y x hadm hY
  root_update r hr' Y x hadm hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hr'
    rcases hr' with ⟨v, -, rfl⟩ | ⟨v, ⟨-, hcore⟩, rfl⟩
    · exact conn_update hp hr hS hc2 v Y x hadm hY
    · exact core_update hp hr hS hc2 v hcore Y x hadm (hown .conn (by simp))
  edge_update e he Y x hadm hY hsrc hown := by
    obtain ⟨v, l, hl, hlive, h, rfl⟩ := mem_edges he
    refine link_update hp hr hS hc2 v hl hlive Y x hadm hY ?_ (hown .conn (by simp))
    have hst : N.states Y l.sender = Y ⟨l.sender, h⟩ := by
      unfold Network.states; exact dif_pos h
    rw [hst]
    exact hsrc

/-- The predicates the requirement needs: `sel` at every edge router. -/
def targets (N : Network) : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter (fun (v : Fin N.size) => tierOf N v.val == 0)).map
    (fun v => (v, .sel))

theorem tierOf_of {v : Fin N.size} {t : Nat} (h : tier (hostOf N v) = some t) : tierOf N v = t := by
  unfold tierOf
  rw [rt v]
  unfold hostOf at h
  rw [h]

theorem conn_root {S : List Nat} (w : Fin N.size) : Connected (roots N) (edges N S) w .conn :=
  .root (⟨w, [], Idx.conn⟩ : Root N.size Idx) (by simp [roots]) (by simp)

theorem tenant_mem_Mc : ∀ i < 8, tenantTag (i + 1) ∈ Mc := by decide

theorem patSane_pat {S : List Nat} (hS : SFacts N S) (v : Nat) : patSane S (pat N S v) = true := by
  unfold pat
  split
  · exact hS.pat2
  · exact hS.pat1

/-- **The property, for a network that passes the checks.** -/
theorem main (N : Network) (p : Prefix) (hp : External p) (S : List Nat)
    (hr : routersOk N = true) (hc2 : N.stepCheck2 = true) (hs : sOk N S = true) :
    N.system.EventuallyStable (Announced N p S []) N.init (External.Requirement N p S) := by
  have hS := sFacts hs
  refine (graph N p S hp hr hS hc2).eventuallyStable (X := N.init) (fun v => inv_empty p S v.val)
    (targets N) ?_ (External.Requirement N p S) ?_
  · intro f hf
    simp only [targets, List.mem_map, List.mem_filter, beq_iff_eq] at hf
    obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hf
    show Connected (roots N) (edges N S) v .sel
    have hch := hS.chain v v.isLt hv
    unfold chainOk at hch
    obtain ⟨l, hl, hll⟩ := Array.any_eq_true'.mp hch
    simp only [Bool.and_eq_true, Array.any_eq_true'] at hll
    obtain ⟨hlive, l', hl', hlive'⟩ := hll
    have hlo := linkFacts ((routerFacts_of hr v.isLt).links l hl)
    rw [rt v] at hl
    let a : Fin N.size := ⟨l.sender, hlo.lt⟩
    have hlo' := linkFacts ((routerFacts_of hr hlo.lt).links l' hl')
    rw [rt a] at hl'
    let c : Fin N.size := ⟨l'.sender, hlo'.lt⟩
    have ht := hlive
    have ht' := hlive'
    simp only [linkLive, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht ht'
    have hta : tierOf N a = 1 := by
      rcases ht.1.1.1 with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [hv] at h1; cases h1
      · exact h2
    have htc : tierOf N c = 2 := by
      rcases ht'.1.1.1 with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hta] at h1; cases h1
    refine .edge ((Edge.mk a Idx.sel v [Idx.conn] Idx.sel : Edge N.size Idx)) (edge_mem hl hlive hlo.lt) ?_
      (fun j hj => by simp at hj; subst hj; exact conn_root v)
    refine .edge ((Edge.mk c Idx.sel a [Idx.conn] Idx.sel : Edge N.size Idx)) (edge_mem hl' hlive' hlo'.lt) ?_
      (fun j hj => by simp at hj; subst hj; exact conn_root a)
    refine .root (⟨c, [Idx.conn], Idx.sel⟩ : Root N.size Idx) ?_ (fun j hj => by simp at hj; subst hj; exact conn_root c)
    simp only [roots, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    exact Or.inr ⟨c, ⟨List.mem_finRange c, htc⟩, rfl⟩
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hsel => ?_⟩
    · have hti : tierOf N i = 0 := tierOf_of hi
      have := hQ (i, .sel) (by
        simp only [targets, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨i, ⟨List.mem_finRange i, hti⟩, rfl⟩)
      obtain ⟨r, hr', hrp⟩ := this
      exact ⟨r, hr', hrp⟩
    · obtain ⟨hrb, hrp⟩ := hsel
      have hg : Good N S i r := (hY i).2 r (by simp [hrb]) hrp
      have hps := patSane_pat hS i
      simp only [patSane, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hps
      refine ⟨?_, fun t ht1 ht8 => ?_⟩
      · show r.communities.contains externalTag = true
        rw [hg.comm externalTag (by simp [Mc])]
        exact hps.1
      · show r.communities.contains (tenantTag t) = true ↔ t ∈ S
        obtain ⟨i', rfl⟩ : ∃ i', t = i' + 1 := ⟨t - 1, by omega⟩
        rw [hg.comm _ (tenant_mem_Mc i' (by omega)), hps.2 i' (by omega)]
        simp

end FatTree.Trial
