import LeanBatfishLib

/-!
# Generic facts used by the solution

* `mem_mainRib_of_least`: the main RIB keeps a route that no other route for its prefix beats;
* `exports_mem_self`: a router exports its own (locally originated) best paths, when it exports
  from its BGP RIB;
* `localBest_nonempty`: locally originated routes keep one route per prefix;
* `render_eq`: an AS path whose rendering is that of a list of AS numbers is that list.
-/

namespace LeanBatfish.Model

open Reasoning

/-- The main RIB keeps a routing route that no routing route for its prefix beats. -/
theorem mem_mainRib_of_least {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hleast : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    exact hleast y hy hyn (by simpa using hynr)
  · exact Or.inl hyn

/-- A router that exports from its BGP RIB sends, over a session without add-path, the export
of each of its best paths that it originated itself. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hfrom : k.config.exportBgpFromBgpRib = true)
    (hself : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfromRib, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfromRib (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hfrom, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- One step of `localBest` keeps a route for each prefix it had one for, and has one for the
route it takes. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) (n : Prefix) :
    let mech := (r.bgp.map (·.originMechanism)).getD .learned
    let acc' := match acc.findIdx? fun o => o.network == r.network &&
        (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    ((∃ y ∈ acc, y.network = n) → ∃ y ∈ acc', y.network = n) ∧
      ∃ y ∈ acc', y.network = r.network := by
  intro mech acc'
  simp only [acc']
  split
  · exact ⟨fun ⟨y, hy, hn⟩ => ⟨y, Array.mem_push_of_mem _ hy, hn⟩, ⟨r, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    have hget : acc[i]! = acc[i] := by simp [hil]
    split
    · refine ⟨fun ⟨y, hy, hn⟩ => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : i = j
        · subst hji
          exact ⟨r, by simp [Array.mem_setIfInBounds hil], by rw [← hn, hnet]⟩
        · refine ⟨acc[j], ?_, hn⟩
          have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
          have := Array.getElem_mem hj'
          rw [Array.getElem_setIfInBounds_ne hj hji] at this
          simpa using this
      · simp [Array.mem_setIfInBounds hil]
    · exact ⟨id, ⟨acc[i], Array.getElem_mem hil, hnet⟩⟩

theorem localBest_foldl (p : BgpProcess) :
    ∀ (rs : List Route) (acc : Array Route) (n : Prefix),
      ((∃ y ∈ acc, y.network = n) ∨ ∃ x ∈ rs, x.network = n) →
      ∃ y ∈ rs.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = n
  | [], acc, n, h => by
    rcases h with h | ⟨x, hx, _⟩
    · simpa using h
    · cases hx
  | r :: rs, acc, n, h => by
    simp only [List.foldl_cons]
    apply localBest_foldl p rs _ n
    have hs := localBest_step p acc r n
    rcases h with h | ⟨x, hx, hxn⟩
    · exact Or.inl (hs.1 h)
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y, hy, hyn⟩ := hs.2
        exact Or.inl ⟨y, hy, hyn.trans hxn⟩
      · exact Or.inr ⟨x, hx, hxn⟩

/-- `localBest` keeps a route for every prefix it is given one for. -/
theorem localBest_nonempty (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  exact localBest_foldl p rs.toList #[] x.network (Or.inr ⟨x, Array.mem_toList_iff.mpr hx, rfl⟩)

/-- **Origination gives a candidate**: what a router redistributes of a route of its old main
RIB, under one of its origination policies, leaves a candidate for the same prefix. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route}
    (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hm
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hzo : z ∈ originated := by
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[z]) ?_ (by simp)
    simp [hz, bind, Except.bind, pure, Except.pure]
  obtain ⟨w, hw, hwn⟩ := localBest_nonempty p hzo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hwn]

end LeanBatfish.Model

/-! ## AS paths from their rendering -/

namespace LeanBatfish.AsPath

/-- Every character of a string satisfies `ok`. -/
def AllC (ok : Char → Bool) (s : String) : Prop := ∀ c ∈ s.toList, ok c = true

theorem allC_append {ok : Char → Bool} {a b : String} (ha : AllC ok a) (hb : AllC ok b) :
    AllC ok (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem allC_intercalate {ok : Char → Bool} {sep : String} (hsep : AllC ok sep) :
    ∀ {l : List String}, (∀ x ∈ l, AllC ok x) → AllC ok (sep.intercalate l)
  | [], _ => by intro c hc; simp at hc
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact allC_append (allC_append (h x (by simp)) hsep)
      (allC_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- The characters of a rendered AS set. -/
def segChar (c : Char) : Bool :=
  c.isDigit || c == ',' || c == '{' || c == '}' || c == '(' || c == ')' || c == '[' || c == ']'

theorem digit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) :
    c.isDigit = true := by
  have h' : c ∈ (Nat.repr n).toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem allC_repr (n : Nat) : AllC segChar (toString n) := by
  intro c hc
  simp [segChar, digit_of_mem_repr hc]

theorem allC_lit (s : String) (h : s.toList.all segChar = true) : AllC segChar s := by
  intro c hc
  exact List.all_eq_true.mp h c hc

theorem allC_seg (s : AsSet) : AllC segChar s.toString := by
  have hbody : AllC segChar (",".intercalate (s.asns.toList.map toString)) :=
    allC_intercalate (allC_lit "," (by decide)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact allC_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  · exact allC_append (allC_append (allC_lit "{" (by decide)) hbody) (allC_lit "}" (by decide))
  · exact allC_append (allC_append (allC_lit "(" (by decide)) hbody) (allC_lit ")" (by decide))
  · exact allC_append (allC_append (allC_lit "[" (by decide)) hbody) (allC_lit "]" (by decide))

theorem space_not_mem {s : String} (h : AllC segChar s) : ' ' ∉ s.toList := by
  intro hc
  have := h ' ' hc
  simp [segChar] at this

/-- An AS set rendered as an AS number is that single AS, outside a confederation. -/
theorem seg_of_toString {s : AsSet} {a : Nat} (h : s.toString = toString a) :
    s.asns.toList = [a] ∧ s.confederation = false := by
  have hbr : ∀ (c : Char) (b : String), c.isDigit = false → c ∈ (b).toList →
      b = toString a → False := by
    intro c b hc hm hb
    rw [hb] at hm
    rw [digit_of_mem_repr hm] at hc
    cases hc
  unfold AsSet.toString at h
  split at h
  · rename_i hconf hsize
    obtain ⟨x, hx⟩ := Array.size_eq_one_iff.mp hsize
    rw [hx] at h ⊢
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
    refine ⟨by simp [Nat.repr_injective h], hconf⟩
  · exact (hbr '{' _ (by decide) (by simp) h).elim
  · exact (hbr '(' _ (by decide) (by simp) h).elim
  · exact (hbr '[' _ (by decide) (by simp) h).elim

theorem segs_of_map : ∀ (xs : List AsSet) (l : List Nat),
    xs.map AsSet.toString = l.map toString →
    xs.map (fun s => (s.asns.toList, s.confederation)) = l.map (fun a => ([a], false))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, a :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := seg_of_toString h.1
    exact ⟨by rw [h1, h2], segs_of_map xs l h.2⟩

/-- **An AS path is what it renders as**: a path whose rendering is that of a nonempty list of
AS numbers consists of those ASes, one per segment, outside confederations. -/
theorem render_eq_ofList {p : AsPath} {l : List Nat} (hl : l ≠ [])
    (h : p.render = " ".intercalate (l.map toString)) :
    p.toList.map (fun s => (s.asns.toList, s.confederation)) = l.map (fun a => ([a], false)) := by
  apply segs_of_map
  have ht := congrArg (fun s : String => s.toList.splitOn ' ') h
  simp only [render, String.toList_intercalate] at ht
  have hsp : (" " : String).toList = [' '] := rfl
  rw [hsp] at ht
  have er : ([' '].intercalate ((l.map toString).map String.toList)).splitOn ' ' =
      (l.map toString).map String.toList :=
    List.splitOn_intercalate ' ' (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, ⟨n, _, rfl⟩, rfl⟩ := hx
      exact space_not_mem (allC_repr n)) (by simpa using hl)
  rw [er] at ht
  have hinj : ∀ a b : String, a.toList = b.toList → a = b := fun a b h => String.toList_inj.mp h
  by_cases hp : p.toList = []
  · rw [hp] at ht
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    simp only [List.map_nil, List.intercalate_nil, List.splitOn_nil, List.map_cons,
      List.cons.injEq] at ht
    have : (toString a).toList ≠ [] := by
      intro he
      have := hinj _ "" (by rw [he]; rfl)
      exact Nat.repr_ne_empty this
    exact (this ht.1.symm).elim
  · have el : ([' '].intercalate ((p.toList.map toString).map String.toList)).splitOn ' ' =
        (p.toList.map toString).map String.toList :=
      List.splitOn_intercalate ' ' (by
        intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, ⟨s, _, rfl⟩, rfl⟩ := hx
        exact space_not_mem (allC_seg s)) (by simpa using hp)
    rw [el] at ht
    exact (List.map_inj_right hinj).mp ht

end LeanBatfish.AsPath
