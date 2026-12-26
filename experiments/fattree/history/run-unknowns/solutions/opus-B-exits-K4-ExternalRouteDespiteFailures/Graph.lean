import experiments.fattree.runs.trial.Live

/-!
# The CB-graph of the fat tree with 4 pods

For the tenants `S` and the cores `W` whose announcement may be missing: the invariant `Inv`,
the predicates `ResOk` and `HasP`, CB-roots `res` at every router and `has` at the cores outside
`W`, CB-edges `has → has` over the links open to `S` (`linkLiveB`).
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

set_option linter.unusedSimpArgs false

/-- The checks of `Cks`, computed. -/
def cksB (S : List Nat) : Bool :=
  allFin.all (fun v => N.routers[v].bgpLinks.all (linkInvB S v) &&
    (tierOf v != 2 || (wanB S v && wanAccB S v)) &&
    !(prof S v).contains Bgp.noAdvertise && !(prof S v).contains Bgp.noExport &&
    (prof S v).contains externalTag &&
    (List.range 8).all (fun t => (prof S v).contains (tenantTag (t + 1)) == decide (t + 1 ∈ S))) &&
  (List.range 8).all (fun t => (wanProf S).contains (tenantTag (t + 1)) == decide (t + 1 ∈ S)) &&
  [downTag, externalTag, Bgp.noExport, Bgp.noAdvertise].all (fun c => !(wanProf S).contains c)

theorem cksB_allS : allS.all cksB = true := by native_decide

theorem range8 {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) : t - 1 ∈ List.range 8 ∧ t - 1 + 1 = t :=
  ⟨List.mem_range.mpr (by omega), by omega⟩

theorem cks_of {S : List Nat} (h : cksB S = true) : Cks S := by
  simp only [cksB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hv, hw⟩, ho⟩ := h
  refine ⟨fun v l hl => ?_, fun v hv2 => ?_, fun v hv2 => ?_, fun v => ?_, fun v => ?_,
    fun v => ?_, fun v t h1 h8 => ?_, fun t h1 h8 => ?_, fun c hc => ?_⟩
  · exact Array.all_eq_true'.mp (hv v (List.mem_finRange v)).1.1.1.1.1 l hl
  · rcases (hv v (List.mem_finRange v)).1.1.1.1.2 with h | h
    · exact absurd hv2 h
    · exact h.1
  · rcases (hv v (List.mem_finRange v)).1.1.1.1.2 with h | h
    · exact absurd hv2 h
    · exact h.2
  · exact (hv v (List.mem_finRange v)).1.1.1.2
  · exact (hv v (List.mem_finRange v)).1.1.2
  · exact (hv v (List.mem_finRange v)).1.2
  · obtain ⟨hm, he⟩ := range8 h1 h8
    have := (hv v (List.mem_finRange v)).2 (t - 1) hm
    rw [he] at this; exact this
  · obtain ⟨hm, he⟩ := range8 h1 h8
    have := hw (t - 1) hm
    rw [he] at this; exact this
  · exact ho c hc

theorem cks_allS {S : List Nat} (h : S ∈ allS) : Cks S :=
  cks_of (List.all_eq_true.mp cksB_allS S h)

/-! ## The graph -/

section
variable (p : Prefix) (S : List Nat) (W : List (Fin N.size))

def Qp (v : Fin N.size) : Idx → RouterState → Prop
  | .res => ResOk v
  | .has => HasP p

theorem mem_roots {r : Root N.size Idx} (h : r ∈ roots W) :
    r = { router := r.router, own := [], concl := .res } ∨
      (r = { router := r.router, own := [.res], concl := .has } ∧ tierOf r.router = 2 ∧
        r.router ∉ W) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at h
  rcases h with ⟨v, _, rfl⟩ | ⟨c, ⟨_, hc, hw⟩, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, hc, ?_⟩
    simpa using hw

theorem mem_edges {e : Edge N.size Idx} (h : e ∈ edges S) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, ∃ hs : l.sender < N.size, linkLiveB S e.dst l = true ∧
      e = { src := ⟨l.sender, hs⟩, prem := .has, dst := e.dst, own := [.res], concl := .has } := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨v, _, l, hl, he⟩ := h
  split at he
  · rename_i hs
    split at he
    · rename_i hlive
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨l, Array.mem_toList_iff.mp hl, hs, hlive, rfl⟩
    · cases he
  · cases he

variable (hp : External p) (hck : Cks S)

def G : SystemCBGraph N.system (Announced N p S W) Idx ({} : RouterState) where
  Inv v X := Inv p S v X
  Q := Qp p
  roots := roots W
  edges := edges S
  edge_ne e he := by
    obtain ⟨l, hl, hs, _, heq⟩ := mem_edges S he
    rw [heq]
    intro h
    have hl2 := liveB_all e.dst
    simp only [liveB, Bool.and_eq_true, Array.all_eq_true'] at hl2
    have := (hl2.1 l hl).1.2
    simp only [bne_iff_ne, ne_eq] at this
    exact this (congrArg Fin.val h)
  inv_empty v := inv_empty p S v
  inv_update v Y x hadm hY := inv_update hp hck v Y x hadm hY
  root_update r hr Y x hadm hY hown := by
    rcases mem_roots W hr with heq | ⟨heq, hc, hw⟩
    · rw [heq]
      obtain ⟨st, hst, hupd⟩ := update_eq r.router Y (announced_nh hadm)
      show ResOk r.router (N.system.update r.router Y x)
      rw [hupd]
      exact res_after r.router _ hst
    · rw [heq]
      have hres : ResOk r.router (Y r.router) := by
        have := hown .res (by rw [heq]; simp)
        exact this
      exact has_root hp hck r.router hc hw Y x hadm hres
  edge_update e he Y x hadm hY hprem hown := by
    obtain ⟨l, hl, hs, hlive, heq⟩ := mem_edges S he
    have hres : ResOk e.dst (Y e.dst) := hown .res (by rw [heq]; simp)
    have hu : HasP p (Y ⟨l.sender, hs⟩) := by
      have := hprem
      rw [heq] at this
      exact this
    rw [heq]
    exact has_edge hp hck e.dst hl hs hlive Y x hadm hY hu hres

end

end FatTree.Sol
