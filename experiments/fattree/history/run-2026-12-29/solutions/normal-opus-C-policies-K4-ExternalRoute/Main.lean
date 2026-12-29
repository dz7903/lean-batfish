import experiments.fattree.runs.trial.Spec

/-!
# One case `(d, t, s)`, from its table of link conditions

`case_stable`: the property in the case `(d, t, s)` from the solver's conditions on the links of the
case (`VcOf`), by `ReachSpec.eventuallyStable`, which builds the converges-before graph of the prefix
(`PrefixProof`).
-/

namespace Company.Policies.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The solver's conditions on the links in case `c`. -/
def VcOf (c : Case) : Prop := ∀ l ∈ ((specOf [c]).table network).links, ((specOf [c]).table network).Vc l

theorem net_eq (cs : List Case) : network = Network.ofSnapshot (specOf cs).snapshot := by
  with_unfolding_all rfl

theorem net_ok0 : (specOf []).netOk network = true := by native_decide

theorem net_ok (cs : List Case) : (specOf cs).netOk network = true := net_ok0

theorem base_in : network.baseIn ownBlocks = true := by native_decide

/-- The gateways are the roots. -/
theorem gw_of : ∀ i : Fin network.size, (28 ≤ i.val && i.val < 32) = true →
    tier (hostOf network i) = some 3 := by native_decide

/-- The branch routers are the targets. -/
theorem br_of : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → i.val < 16 := by
  native_decide

/-- Every branch router is reached from the gateways over delivering links, in every case. -/
theorem reach_all : ∀ d < 4, ∀ t < 4, ∀ s < 3,
    (specOf [(d + 1, t + 1, s + 1)]).reachOk network 3 (fun v => decide (v < 16)) = true := by
  native_decide

theorem parses1 : parsesTo (classRegex 1) cls1 = true := by native_decide
theorem parses2 : parsesTo (classRegex 2) cls2 = true := by native_decide
theorem parses3 : parsesTo (classRegex 3) cls3 = true := by native_decide
theorem parses4 : parsesTo (classRegex 4) cls4 = true := by native_decide

theorem inClass_iff {u : Nat} {re : Regex} (h : parsesTo (classRegex u) re = true) (r : Route) :
    InClass u r ↔ re.find r.asPath.render = true := by
  unfold InClass
  rw [regexFind_of_parsesTo h]
  constructor
  · intro h'; injection h'
  · intro h'; rw [h']; rfl

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem classR_of {t : Nat} {r : Route} (h : OfClass t r) : ClassR t r := by
  have k : ∀ u re, 1 ≤ u → u ≤ 4 → parsesTo (classRegex u) re = true → re.find r.asPath.render = (t == u) :=
    fun u re h1 h4 hp => bool_eq_of_iff ((inClass_iff hp r).symm.trans ((h u h1 h4).trans
      (by simp only [beq_iff_eq]; exact ⟨fun e => e.symm, fun e => e.symm⟩)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact k 1 cls1 (by omega) (by omega) parses1
  · exact k 2 cls2 (by omega) (by omega) parses2
  · exact k 3 cls3 (by omega) (by omega) parses3
  · exact k 4 cls4 (by omega) (by omega) parses4

theorem ofClass_of {t : Nat} {r : Route} (h : ClassR t r) : OfClass t r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro u hu1 hu4
  have : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [inClass_iff parses1, h1]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  · rw [inClass_iff parses2, h2]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  · rw [inClass_iff parses3, h3]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  · rw [inClass_iff parses4, h4]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩

theorem serviceR_of {s : Nat} {r : Route} (h : OfService s r) : ServiceR s r := by
  have k : ∀ u, 1 ≤ u → u ≤ 3 → r.communities.contains (serviceTag u) = (s == u) := fun u h1 h3 =>
    bool_eq_of_iff ((h u h1 h3).trans (by simp only [beq_iff_eq]; exact ⟨fun e => e.symm, fun e => e.symm⟩))
  refine ⟨?_, ?_, ?_⟩
  · exact k 1 (by omega) (by omega)
  · exact k 2 (by omega) (by omega)
  · exact k 3 (by omega) (by omega)

theorem ofService_of {s : Nat} {r : Route} (h : ServiceR s r) : OfService s r := by
  obtain ⟨h1, h2, h3⟩ := h
  intro u hu1 hu3
  have : u = 1 ∨ u = 2 ∨ u = 3 := by omega
  show r.communities.contains (serviceTag u) = true ↔ u = s
  rcases this with rfl | rfl | rfl
  · rw [h1]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  · rw [h2]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  · rw [h3]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩

/-- An announcement of the prefix satisfies `M`. -/
theorem m_of {p : Prefix} {d t s : Nat} (hd : InDest d p) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin, a.2 = announcement a.1 network asPath communities med origin)
    (hn : a.2.network = p) (ho : InOrder t s a.2) : M (d, t, s) a.2 := by
  obtain ⟨hc, hs, ⟨asns, hpath, hasns⟩, h1, h2, h3, h4⟩ := ho
  obtain ⟨nw, path, comms, med, origin, he⟩ := ha
  refine ⟨by rw [he]; rfl, by rw [he]; rfl, by unfold InDestR; rw [hn]; exact hd, classR_of hc, serviceR_of hs, ?_,
    h2, h1, h3, h4⟩
  show InRe (AsPath.render a.2.asPath) (pathRe 3).lang
  rw [hpath]
  exact inRe_path (inRe_literal (by decide)) fun b hb => inRe_lessThan (hasns b hb).1 (hasns b hb).2

theorem case_stable (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hvc : VcOf (d, t, s))
    (hreach : (specOf [(d, t, s)]).reachOk network 3 (fun v => decide (v < 16)) = true) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  refine ReachSpec.eventuallyStable (S := specOf [(d, t, s)]) (c := (d, t, s)) (net_eq _) (net_ok _) hvc
    ?_ (by simp [specOf]) (Network.base_ne base_in hp) ?_ ?_ ?_ hreach _ ?_
  · rintro ⟨k, d', t', s'⟩ r h
    exact ⟨h.1, h.2.1⟩
  · intro i x hx a ha
    obtain ⟨nw, path, comms, med, origin, he⟩ := hx.1 a ha
    rw [he]; rfl
  · intro i x hx a ha hn
    exact m_of hd (hx.1 a ha) hn (hx.2.1 a ha hn)
  · intro i x hi hx
    exact hx.2.2 (gw_of i hi)
  · intro X hsel hP
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hn⟩ := hsel i (by simpa using br_of i hi)
      exact ⟨r, hr, hn⟩
    · have h := (hP i r hr.1 hr.2).1
      obtain ⟨_, _, _, hc, hs, _, he, _⟩ := h
      exact ⟨he, ofClass_of hc, ofService_of hs⟩

end Company.Policies.K4.Sol
