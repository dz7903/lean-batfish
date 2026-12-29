import experiments.fattree.runs.trial.Main

/-!
# The checks, computed

Boolean versions of `RouterOK` and `LiveOK`, and their soundness.
-/

namespace FT

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy

def connB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 && c.metric == 0 &&
    c.network == Prefix.make ip c.network.len

theorem connOk_of (r : Router) (ip : Ip) (h : connB r ip = true) : ConnOk r ip := by
  unfold connB at h
  rw [Array.any_eq_true] at h
  obtain ⟨i, hi, h⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨r.base[i], Array.getElem_mem hi, h1, h2, h3, h4, r.base[i].network.len.val,
    r.base[i].network.len.isLt, h5⟩

def linkOKB (N : Network) (T : Tab) (t : Nat) (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    !useOutputAttributesFor N.routers[l.sender].config &&
    l.session.reverse.isEbgp && l.session.reverse.localEnd.af.capabilities.sendCommunity &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    fabTok l.session.reverse.localAs &&
    linkB N.routers[l.sender].config l.session.reverse r.config l.session (rvOf T (dep N l.sender) t)
      (rvOf T (dep N l.sender + 1) t) (decide (0 < dep N l.sender)) true (Qlink (dep N i) (dep N l.sender))
      false
  else false

def routerOKB (N : Network) (T : Tab) (t : Nat) (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  (match r.bgp with
    | some bp => bp.aggregates.isEmpty
    | none => false) &&
  r.announcements.isEmpty && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty &&
  r.base.all (fun b => FatTree.fabricBlocks.any (·.containsPrefix b.network)) &&
  !useOutputAttributesFor r.config &&
  r.bgpLinks.all (linkOKB N T t i r) &&
  r.externalPeers.all (fun e => dep N i == 0 && wanB r.config e.2 (rvOf T 0 t) false false Q0 false) &&
  r.config.asPathAccessLists.all (fun nl => nl.2.lines.all (fun line => (T.regs.lookup line.regex).isSome))

theorem find?_mem {α : Type} {m : NameMap α} {name : String} {a : α} (h : m.find? name = some a) :
    ∃ x ∈ m, x.2 = a := by
  unfold NameMap.find? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, Array.mem_of_find?_eq_some hx, rfl⟩

theorem routerOK_of (N : Network) (T : Tab) (t : Nat) (i : Nat) (r : Router)
    (h : routerOKB N T t i r = true) : RouterOK N T t i r := by
  unfold routerOKB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hann⟩, hospf⟩, hisis⟩, hstat⟩, hgen⟩, hbase⟩, hfmt⟩, hlinks⟩, hext⟩, hrx⟩ := h
  refine ⟨hidx, ?_, hann, hospf, hisis, hstat, hgen, hbase, hfmt, ?_, ?_, ?_⟩
  · split at hbgp
    · rename_i bp hbp; exact ⟨bp, hbp, by simpa using hbgp⟩
    · cases hbgp
  · intro l hl
    have := hlinks l hl
    unfold linkOKB at this
    split at this
    · rename_i hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at this
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
      exact ⟨hs, h1, h2, h3, h4, h5, h6, h7⟩
    · cases this
  · intro e he
    exact hext e he
  · intro name l hl line hline
    obtain ⟨x, hx, rfl⟩ := find?_mem hl
    exact hrx x hx line hline

def linkLiveB (N : Network) (T : Tab) (t : Nat) (blOf : Nat → List Nat) (i : Nat)
    (r : Router) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    decide (dep N l.sender + 1 ≤ 2) &&
    linkB N.routers[l.sender].config l.session.reverse r.config l.session (rvOf T (dep N l.sender) t)
      (rvOf T (dep N l.sender + 1) t) (decide (0 < dep N l.sender)) true (Qlink (dep N i) (dep N l.sender))
      true &&
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    l.session.reverse.advertiseInactive &&
    !(blOf (dep N l.sender)).contains l.session.localAs &&
    decide (4200000000 ≤ l.session.localAs) &&
    l.session.localAs != l.session.reverse.localAs &&
    connB r l.session.reverse.localIp
  else false

theorem linkLive_of (N : Network) (T : Tab) (t : Nat) (blOf : Nat → List Nat)
    (hbl : ∀ d, d ≤ 2 → blOf d = belowL N d) (i : Nat) (r : Router) (l : BgpLink)
    (h : linkLiveB N T t blOf i r l = true) : LinkLive N T t i r l := by
  unfold linkLiveB at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', bne_iff_ne,
      ne_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hpass⟩, hmode⟩, hadv⟩, hbl'⟩, has⟩, hne⟩, hconn⟩ := h
    have hdk := dep_le N l.sender
    rw [hbl _ (by omega)] at hbl'
    refine ⟨hs, hd, hpass, hmode, hadv, ?_, has, hne, connOk_of r _ hconn⟩
    intro hm
    have := List.contains_iff_mem.mpr hm
    rw [this] at hbl'; cases hbl'
  · cases h

def extLiveB (T : Tab) (t : Nat) (r : Router) : Bool :=
  r.externalPeers.all fun e => wanB r.config e.2 (rvOf T 0 t) false false Q0 true &&
    decide (4200000000 ≤ e.2.localAs) && connB r e.1

theorem extLive_of (T : Tab) (t : Nat) (r : Router) (h : extLiveB T t r = true) :
    ExtLive T t r := by
  intro e he
  unfold extLiveB at h
  have := (Array.all_eq_true'.mp h) e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, connOk_of r _ this.2⟩

def liveOKB (N : Network) (T : Tab) (t : Nat) (blOf : Nat → List Nat) : Bool :=
  (List.range N.size).all fun i => if h : i < N.size then
    (tierAt N i h != some 2 || extLiveB T t N.routers[i]) &&
    (tierAt N i h != some 1 || N.routers[i].bgpLinks.any (fun l => linkLiveB N T t blOf i N.routers[i] l &&
      (if h' : l.sender < N.size then tierAt N l.sender h' == some 2 else false))) &&
    (tierAt N i h != some 0 || N.routers[i].bgpLinks.any (fun l => linkLiveB N T t blOf i N.routers[i] l &&
      (if h' : l.sender < N.size then tierAt N l.sender h' == some 1 else false)))
  else true

theorem liveOK_of (N : Network) (T : Tab) (t : Nat) (blOf : Nat → List Nat)
    (hbl : ∀ d, d ≤ 2 → blOf d = belowL N d) (h : liveOKB N T t blOf = true) : LiveOK N T t := by
  intro i hi
  unfold liveOKB at h
  have := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
  simp only [hi, dite_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨h2, h1⟩, h0⟩ := this
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · rcases h2 with h | h
    · exact absurd ht h
    · exact extLive_of T t _ h
  · rcases h1 with h | h
    · exact absurd ht h
    · rw [Array.any_eq_true] at h
      obtain ⟨j, hj, h⟩ := h
      simp only [Bool.and_eq_true] at h
      refine ⟨_, Array.getElem_mem hj, linkLive_of N T t blOf hbl i _ _ h.1, ?_⟩
      split at h
      · rename_i hs; exact ⟨hs, by simpa using h.2⟩
      · cases h.2
  · rcases h0 with h | h
    · exact absurd ht h
    · rw [Array.any_eq_true] at h
      obtain ⟨j, hj, h⟩ := h
      simp only [Bool.and_eq_true] at h
      refine ⟨_, Array.getElem_mem hj, linkLive_of N T t blOf hbl i _ _ h.1, ?_⟩
      split at h
      · rename_i hs; exact ⟨hs, by simpa using h.2⟩
      · cases h.2

def allRouterOKB (N : Network) (T : Tab) (t : Nat) : Bool :=
  (List.range N.size).all fun i => if h : i < N.size then routerOKB N T t i N.routers[i] else true

theorem allRouterOK_of (N : Network) (T : Tab) (t : Nat) (h : allRouterOKB N T t = true) :
    ∀ (j : Nat) (hj : j < N.size), RouterOK N T t j N.routers[j] := by
  intro j hj
  have := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  simp only [hj, dite_true] at this
  exact routerOK_of N T t j _ this

end FT
