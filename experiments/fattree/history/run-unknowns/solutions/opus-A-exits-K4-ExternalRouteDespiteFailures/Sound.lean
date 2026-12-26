import experiments.fattree.runs.trial.Abs

/-!
# Soundness of the abstract interpreter
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

theorem acl_loop (ctx : CommunityContext) (f : Nat) (s : CommunitySet)
    (g : CommunitySetMatchExpr → Option Bool)
    (hg : ∀ e b, g e = some b → CommunitySetMatchExpr.eval ctx f e s = .ok b) :
    ∀ (l : List (LineAction × CommunitySetMatchExpr)) (v : Bool), aclWith g l = some v →
      CommunitySetMatchExpr.eval ctx (f + 1) (.acl l.toArray) s = .ok v := by
  intro l
  induction l with
  | nil => intro v h; simp [aclWith] at h; subst h; rfl
  | cons x rest ih =>
    intro v h
    obtain ⟨act, e⟩ := x
    simp only [aclWith] at h
    simp only [CommunitySetMatchExpr.eval] at ih ⊢
    rw [← Array.forIn_toList] at ih ⊢
    split at h
    · rename_i hge
      simp only [Option.some.injEq] at h; subst h
      simp [List.forIn_cons, hg e true hge, bind, Except.bind, pure, Except.pure]
    · rename_i hge
      have := ih v h
      simp only [List.toList_toArray, List.forIn_cons, hg e false hge] at this ⊢
      simpa [bind, Except.bind, pure, Except.pure] using this
    · cases h

theorem aCsm_sound (E : AEnv) (ctx : CommunityContext) (s : CommunitySet)
    (hc : ctx.config = E.cfg) (hs : ∀ c ∈ tracked, s.contains c = E.K c) :
    ∀ fuel me v, aCsm E fuel me = some v → CommunitySetMatchExpr.eval ctx fuel me s = .ok v := by
  intro fuel
  induction fuel with
  | zero => intro me v h; simp [aCsm] at h
  | succ f ih =>
    intro me v h
    match f, me with
    | f + 1, .hasCommunity (.is c) =>
      simp only [aCsm] at h
      split at h
      · rename_i hct
        simp only [Option.some.injEq] at h; subst h
        simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
        rw [Array.anyM_pure]
        rw [← hs c hct]
        simp only [CommunitySet.contains, Array.contains_eq_any_beq]
        congr 2
        funext x; exact Bool.beq_comm
      · cases h
    | 0, .hasCommunity (.is c) => simp [aCsm] at h
    | f, .reference name =>
      simp only [aCsm] at h
      simp only [CommunitySetMatchExpr.eval, hc]
      split at h
      · rename_i e he; rw [he]; exact ih e v h
      · cases h
    | f, .acl lines =>
      simp only [aCsm] at h
      exact acl_loop ctx f s (aCsm E f) (fun e b hb => ih e b hb) _ v h
    | f, .hasCommunity (.inSet _) | f, .hasCommunity (.matchAll _) | f, .hasCommunity (.matchAny _)
    | f, .hasCommunity (.not _) | f, .hasCommunity (.regex _ _) | f, .hasCommunity (.reference _)
    | f, .hasCommunity .allStandard | f, .hasCommunity .allExtended | f, .hasCommunity .allLarge
    | f, .hasCommunity (.acl _) | f, .hasCommunity (.standardHigh _)
    | f, .hasCommunity (.standardLow _) | f, .hasCommunity .routeTargetExtended
    | f, .hasCommunity .siteOfOriginExtended | f, .hasCommunity .vpnDistinguisherExtended
    | f, .hasCommunity (.opaqueExtended _ _) | f, .hasCommunity (.extendedGlobalAdmin _)
    | f, .hasCommunity (.extendedGlobalAdminHigh _) | f, .hasCommunity (.extendedGlobalAdminLow _)
    | f, .hasCommunity (.extendedLocalAdmin _)
    | f, .hasSize _ | f, .matchAll _ | f, .matchAny _ | f, .not _ | f, .regex _ _ =>
      cases f <;> simp [aCsm] at h

end FatTree.Exits.K4.Trial

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

theorem or_not_eq_and {x y m : UInt32} (h : (x ||| ~~~m) = (y ||| ~~~m)) :
    (x &&& m) = (y &&& m) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and] at *
  simp only [BitVec.getElem_and, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;>
    cases hm : m.toBitVec.getLsbD i <;> simp_all

theorem under_mem_contains (q : Prefix) (hq : q.addr.bits &&& netmask q.len = q.addr.bits)
    (n : Prefix) (h : (NetRange.under q q.len.val 32).mem n = true) : q.containsPrefix n = true := by
  simp only [NetRange.mem, NetRange.under, IpWildcard.ofPrefix, IpWildcard.make,
    IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, UInt32.not_not, Nat.max_self] at h
  obtain ⟨hx, hl, _⟩ := h
  have := or_not_eq_and hx
  simp only [UInt32.and_assoc, UInt32.and_self] at this
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨Fin.le_def.mpr hl, ?_⟩
  rw [this, hq]

theorem fabricBlocks_masked : ∀ q ∈ fabricBlocks, q.addr.bits &&& netmask q.len = q.addr.bits := by
  decide

theorem permits_false_of_fabricOnly {l : RouteFilterList} (hl : fabricOnly l = true) {n : Prefix}
    (hn : External n) : l.permits n = false := by
  cases h : l.permits n with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r, hr, hmem⟩ := RouteFilterList.permits_bound h
    simp only [RouteFilterList.permitRanges, List.mem_map, List.mem_filter] at hr
    obtain ⟨line, ⟨hline, hperm⟩, rfl⟩ := hr
    simp only [fabricOnly, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true] at hl
    rcases hl _ (Array.mem_toList_iff.mp hline) with hne | ⟨q, hq, hsub⟩
    · simp at hperm; exact hne hperm
    · have := under_mem_contains q (fabricBlocks_masked q hq) n (NetRange.mem_of_subset hmem hsub)
      rw [hn q hq] at this; cases this

end FatTree.Exits.K4.Trial
