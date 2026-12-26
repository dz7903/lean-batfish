import experiments.fattree.runs.trial.Inv

/-!
# What the WAN announces is on the cores' menu

From the setting (`Announced`): an announcement of the prefix is in order (`InOrder`), so it has
none of the fabric's ASes on its path, none of its marks, the tenants `S`, and a prefix outside
the fabric, which the cores' prefix list `FABRIC` does not match (bit by bit).
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem permits_false (l : RouteFilterList) (q : Prefix)
    (h : ∀ line ∈ l.lines, line.ipWildcard.containsIp q.addr = true →
      line.lengthRange.contains q.len = true → False) : l.permits q = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hline
    have hm := Array.mem_of_find?_eq_some hline
    have hp := Array.find?_some hline
    simp only [Bool.and_eq_true] at hp
    exact (h line hm hp.1 hp.2).elim
  · rfl

theorem nm8 : netmask ((8 : Fin 33) : Nat) = 4278190080 := by decide
theorem nm12 : netmask ((12 : Fin 33) : Nat) = 4293918720 := by decide
theorem nm10 : netmask ((10 : Fin 33) : Nat) = 4290772992 := by decide
theorem nm15 : netmask ((15 : Fin 33) : Nat) = 4294836224 := by decide

theorem or_and_eq (x m nm : UInt32) (hmn : m &&& nm = 0) : (x ||| m) &&& nm = x &&& nm := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec hmn
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right] at h ⊢
  rw [h]
  simp

theorem bits_gen (x c m nm : UInt32) (hmn : m &&& nm = 0) (hcn : c &&& nm = c)
    (h : ((x ||| m) == (c ||| m)) = true) : ((x &&& nm) == c) = true := by
  have h' : x ||| m = c ||| m := by simpa using h
  have := congrArg (· &&& nm) h'
  simp only [or_and_eq _ _ _ hmn, hcn] at this
  simp [this]

theorem bits1 (x : UInt32) (h : ((x ||| 16777215) == (167772160 ||| 16777215)) = true) :
    ((x &&& 4278190080) == 167772160) = true := bits_gen _ _ _ _ (by decide) (by decide) h
theorem bits2 (x : UInt32) (h : ((x ||| 1048575) == (2886729728 ||| 1048575)) = true) :
    ((x &&& 4293918720) == 2886729728) = true := bits_gen _ _ _ _ (by decide) (by decide) h
theorem bits3 (x : UInt32) (h : ((x ||| 4194303) == (1681915904 ||| 4194303)) = true) :
    ((x &&& 4290772992) == 1681915904) = true := bits_gen _ _ _ _ (by decide) (by decide) h
theorem bits4 (x : UInt32) (h : ((x ||| 131071) == (3323068416 ||| 131071)) = true) :
    ((x &&& 4294836224) == 3323068416) = true := bits_gen _ _ _ _ (by decide) (by decide) h

theorem fb1 : (⟨⟨167772160⟩, 8⟩ : Prefix) ∈ fabricBlocks := by decide
theorem fb2 : (⟨⟨2886729728⟩, 12⟩ : Prefix) ∈ fabricBlocks := by decide
theorem fb3 : (⟨⟨1681915904⟩, 10⟩ : Prefix) ∈ fabricBlocks := by decide
theorem fb4 : (⟨⟨3323068416⟩, 15⟩ : Prefix) ∈ fabricBlocks := by decide

/-- The cores' prefix list `FABRIC` does not match a prefix outside the fabric. -/
theorem fabric_permits {q : Prefix} (hq : External q) (c : Nat) (hc : c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11) :
    ∀ l, snapshot.configs[c]!.routeFilterLists.find? "FABRIC" = some l → l.permits q = false := by
  have e1 := hq _ fb1
  have e2 := hq _ fb2
  have e3 := hq _ fb3
  have e4 := hq _ fb4
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Fin.le_def, nm8, nm12, nm10, nm15] at e1 e2 e3 e4
  intro l hl
  apply permits_false
  intro line hline hip hlen
  rcases hc with rfl | rfl | rfl | rfl <;>
  · simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hl
    subst hl
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hline
    rcases hline with rfl | rfl | rfl | rfl
    all_goals simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, decide_eq_true_eq] at hip hlen
    · rcases e1 with h | h
      · exact h hlen.1
      · rw [bits1 _ hip] at h; cases h
    · rcases e2 with h | h
      · exact h hlen.1
      · rw [bits2 _ hip] at h; cases h
    · rcases e3 with h | h
      · exact h hlen.1
      · rw [bits3 _ hip] at h; cases h
    · rcases e4 with h | h
      · exact h hlen.1
      · rw [bits4 _ hip] at h; cases h

theorem noAs_of_bound {path : AsPath} (h : ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000)
    {l : List Nat} (hl : ∀ a ∈ l, 4200000000 ≤ a) :
    ∀ a ∈ l, Bgp.AsPath.containsAs path a = false := by
  intro a ha
  have hge := hl a ha
  cases hc : Bgp.AsPath.containsAs path a
  · rfl
  · simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true',
      Array.contains_iff_mem] at hc
    obtain ⟨s, hs, has⟩ := hc
    exact absurd (h s hs a has) (Nat.not_lt.mpr hge)

theorem noAs_lowAses {path : AsPath} (h : ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000) :
    ∀ a ∈ lowAses, Bgp.AsPath.containsAs path a = false :=
  noAs_of_bound h (by decide)

theorem noAs_coreAses {path : AsPath} (h : ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000) :
    ∀ a ∈ coreAses, Bgp.AsPath.containsAs path a = false :=
  noAs_of_bound h (by decide)

theorem no_fabric : ∀ k : Fin 20, k.val ≠ 8 → k.val ≠ 9 → k.val ≠ 10 → k.val ≠ 11 →
    snapshot.configs[k.val]!.routeFilterLists.find? "FABRIC" = none := by native_decide

theorem ten_of_forTenants {S : List Nat} {r : Route} (h : ForTenants S r) : Ten S r := by
  intro t ht
  have h1 : 1 ≤ t ∧ t ≤ 8 := by simp at ht; omega
  have := h t h1.1 h1.2
  cases hc : (communitiesOf r).contains (tenantTag t)
  · rw [hc] at this; simp only [Bool.false_eq_true, false_iff] at this; simp [this]
  · rw [hc] at this; simp only [true_iff] at this; simp [this]

/-- **What the WAN announces for the prefix is on every router's menu.** -/
theorem menu_of_announced {p : Prefix} {S : List Nat} {W : List (Fin network.size)}
    {i : Fin network.size} {x : Input} (hp : External p) (hadm : Announced network p S W i x)
    (k : Fin 20) : ∀ a ∈ x, InBlock (block p) a.2 → Mn S k.val a.1 a.2 := by
  intro a ha hin
  have hnet : a.2.network = p := by simpa [InBlock, block] using hin
  obtain ⟨net, path, comms, med, origin, ha2⟩ := hadm.1 a ha
  have hord := hadm.2.1 a ha hnet
  obtain ⟨hten, hdown, hext, hnoexp, hnoadv, hpath⟩ := hord
  refine ⟨?_, ten_of_forTenants hten⟩
  have hfab : ∀ l, snapshot.configs[k.val]!.routeFilterLists.find? "FABRIC" = some l →
      l.permits a.2.network = false := by
    rw [hnet]
    by_cases h8 : k.val = 8
    · exact fabric_permits hp _ (by omega)
    by_cases h9 : k.val = 9
    · exact fabric_permits hp _ (by omega)
    by_cases h10 : k.val = 10
    · exact fabric_permits hp _ (by omega)
    by_cases h11 : k.val = 11
    · exact fabric_permits hp _ (by omega)
    intro l hl
    rw [no_fabric k h8 h9 h10 h11] at hl
    cases hl
  rw [ha2] at hdown hext hnoexp hnoadv hpath hfab ⊢
  refine ⟨rfl, rfl, rfl, hdown, hext, hnoexp, hnoadv, ?_, ?_, hfab⟩
  · exact noAs_lowAses hpath
  · exact noAs_coreAses hpath

end FatTree.Exits.K4.Sol
