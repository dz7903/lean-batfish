import experiments.fattree.runs.trial.Conv
set_option linter.unusedSimpArgs false

/-!
# The CB-graph, and eventual stability from it
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

section
variable (N : Network) (o : Fin N.size) (d : Fin N.size → Nat)

/-- The CB-roots: every router builds its main RIB with its base routes; `edge0_0`, with
them, selects its own route for the destination. -/
def roots : List (Root N.size Bool) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := o, own := [false], concl := true }]

/-- The CB-edge of a session of router `v`, if its neighbor is one hop closer to `edge0_0`. -/
def edgeOf (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Bool) :=
  if h : l.sender < N.size then
    if l.sender ≠ v.val ∧ d v = d ⟨l.sender, h⟩ + 1 then
      some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
    else none
  else none

/-- The CB-edges: over each session toward `edge0_0`. -/
def edges : List (Edge N.size Bool) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap (edgeOf N d v)

theorem mem_edges {e : Edge N.size Bool} (he : e ∈ edges N d) :
    ∃ v, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size, l.sender ≠ v.val ∧
      d v = d ⟨l.sender, h⟩ + 1 ∧
      e = { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true } := by
  unfold edges at he
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  unfold edgeOf at he
  split at he
  · rename_i h
    split at he
    · rename_i hc
      cases he
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hc.1, hc.2, rfl⟩
    · cases he
  · cases he

/-- The certificate check: every router's predicate `true` ends a chain of the CB-graph. -/
def chainsB : Bool :=
  let R := roots N o
  let E := edges N d
  let S := Search.make R E
  (List.finRange N.size).all fun v => chainsOk R E 0 v true (S.findChains 1 v true)

theorem connected_of_chainsB (h : chainsB N o d = true) (v : Fin N.size) :
    Connected (roots N o) (edges N d) v true := by
  unfold chainsB at h
  simp only [List.all_eq_true] at h
  have := connected_of_chainsOk (F := []) (h v (List.mem_finRange v)) [] (Nat.le_refl _) (by simp)
  simpa using this

variable {N o d} {asn : Fin N.size → Nat}

/-- **The CB-graph** of the network. -/
def cbGraph (H : Hyps N o d asn) : SystemCBGraph N.system (Quiet N) Bool ({} : RouterState) where
  Inv := Inv N d asn
  Q := Q N d
  roots := roots N o
  edges := edges N d
  edge_ne e he := by
    obtain ⟨v, l, _, h, hne, _, rfl⟩ := mem_edges N d he
    intro heq
    exact hne (congrArg Fin.val heq)
  inv_empty v := ⟨by simp, by simp⟩
  inv_update v Y x hx hY := inv_update H v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact root_conn H v Y x hx
    · simp only [List.mem_singleton] at hr
      subst hr
      exact root_dst H Y x hx hY (hown false (by simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨v, l, hl, h, _, hd, rfl⟩ := mem_edges N d he
    exact edge_dst H hl h hd Y x hx hY hprem (hown false (by simp))

/-- **Eventual stability**, from the CB-graph. -/
theorem valley_free_of (H : Hyps N o d asn) (hc : chainsB N o d = true) :
    N.system.EventuallyStable (Quiet N) N.init (EdgeValleyFree.Requirement N) := by
  refine (cbGraph H).eventuallyStable (fun v => ⟨by simp [Network.init], by simp [Network.init]⟩)
    ((List.finRange N.size).map fun v => (v, true))
    (fun f hf => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact connected_of_chainsB N o d hc v)
    _ (fun Y hInv hQ => ?_)
  have hQ' : ∀ v, Q N d v true (Y v) := fun v => hQ (v, true) (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
  refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
  · obtain ⟨⟨x, hx, hxd, _⟩, _⟩ := hQ' i
    exact ⟨x, hx, hxd⟩
  · have hgood := ((hInv i).1 r hr.1 hr.2).1
    exact valleyFree_of_good N d asn hgood ((hQ' i).2 r hr.1 hr.2) hi (H.edgeD i hi)

end

end FatTree.PlainProof
