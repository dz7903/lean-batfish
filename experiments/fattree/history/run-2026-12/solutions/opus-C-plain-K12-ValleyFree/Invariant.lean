import experiments.fattree.runs.trial.LinksVc
import experiments.fattree.runs.trial.Origin

/-!
# The invariant: every router keeps the destination's block within its interface

`KeepsBlockP` with the interfaces `Iface (role i)`, kept by every update (`step_blockP`), from
the conditions on each router (`BlockRouterP`): configuration facts checked by computation,
the origination at `edge0_0` (`origin_vc`), and the links' conditions (`linksOk`).
-/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Iface (role i)

/-- No peer outside the network. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

/-! ## Configuration facts, by computation -/

def originList : List (Option String × OriginMechanism) :=
  [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)]

/-- The facts about router `i` the proof uses. None mentions a route of the destination other
than the base routes of the configurations. -/
def routerFactsOf (r : Router) (i : Nat) : Bool :=
  r.index == i &&
  (r.base.all fun y => !blk y.network ||
    (y.bgp.isNone && !y.generated && y.metric == 0 && role i == .e00)) &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.announcements.isEmpty && r.externalPeers.isEmpty && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && bgpOrigination r.config p == originList
    | none => false) &&
  (r.bgpLinks.all fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && l.sender < network.size) &&
  uniqueHost snapshot (snapshot.configs[i]!).hostname &&
  r.config.hostname == (snapshot.configs[i]!).hostname &&
  ((role i == .e00) == (i == 108))

def routerFacts (i : Nat) : Bool :=
  if h : i < network.size then routerFactsOf (network.routers[i]'h) i else false

def allFacts : Bool :=
  network.size == snapshot.configs.size && network.size == 180 &&
    (List.range network.size).all routerFacts

theorem allFacts_ok : allFacts = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem allFacts_parts : network.size = snapshot.configs.size ∧ network.size = 180 ∧
    ∀ i, i < network.size → routerFacts i = true := by
  have h := allFacts_ok
  unfold allFacts at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, fun i hi => List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)⟩

theorem facts (i : Fin network.size) : routerFactsOf (network.routers[i.val]'i.isLt) i.val = true := by
  have := allFacts_parts.2.2 i i.isLt
  unfold routerFacts at this
  rw [dif_pos i.isLt] at this
  exact this

theorem size_eq : network.size = snapshot.configs.size := allFacts_parts.1

theorem config_mem (i : Fin network.size) :
    (network.routers[i.val]'i.isLt).config ∈ snapshot.configs :=
  config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨i.val, i.isLt⟩

def hostFactsOf (r : Router) (i : Nat) : Bool :=
  if h : i < snapshot.configs.size then
    uniqueHost snapshot (snapshot.configs[i]'h).hostname &&
      r.config.hostname == (snapshot.configs[i]'h).hostname
  else false

def hostFacts : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then hostFactsOf (network.routers[i]'h) i else false

theorem hostFacts_ok : hostFacts = true := by native_decide

/-- **The bridge**: router `i`'s configuration is the snapshot's `i`-th. -/
theorem config_eq (i : Fin network.size) :
    (network.routers[i.val]'i.isLt).config = configAt snapshot i.val := by
  have h := List.all_eq_true.mp hostFacts_ok i (List.mem_range.mpr i.isLt)
  rw [dif_pos i.isLt] at h
  have hj : i.val < snapshot.configs.size := size_eq ▸ i.isLt
  unfold hostFactsOf at h
  rw [dif_pos hj, Bool.and_eq_true, beq_iff_eq] at h
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hj]
  exact config_eq_of_hostname snapshot (config_mem i) hj h.1 h.2


/-! ## The conditions on each router -/

theorem triple_weaken' {α : Type} {x : EvalM α} {Q R : α → Prop} {E E' : String → Prop}
    (ht : Triple x True Q E) (hQR : ∀ a, Q a → R a) (hE : ∀ m, E m → E' m) :
    Triple x True R E' := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQR a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

theorem all_of_isEmpty {α : Type} {xs : Array α} {f : α → Bool} (h : xs.isEmpty = true) :
    xs.all f = true := by
  rw [Array.isEmpty_iff] at h
  subst h
  simp

/-- The specification of the link from `l.sender` to router `i` that keeps routes. -/
def keepSpec (i : Nat) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := i, session := l.session,
    label := { deliver := false, src := role l.sender, dst := role i } }

def mainSpec (i : Nat) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := i, session := l.session, main := true,
    label := { deliver := false, main := true, src := role l.sender, dst := role i } }

def deliverSpec (i : Nat) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := i, session := l.session,
    label := { deliver := true, src := role l.sender, dst := role i } }

theorem mem_links_of (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i.val]'i.isLt).bgpLinks) {s : LinkSpec Label}
    (hs : s ∈ [keepSpec i l] ++
      (if dist (role i) = dist (role l.sender) + 1 then [deliverSpec i l] else []) ++
      (if role l.sender = .e00 then [mainSpec i l] else [])) : s ∈ links := by
  unfold links
  refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
  rw [dif_pos i.isLt]
  exact List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, hs⟩

theorem keep_mem (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i.val]'i.isLt).bgpLinks) : keepSpec i l ∈ links :=
  mem_links_of i hl (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))

theorem main_mem (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i.val]'i.isLt).bgpLinks) (he : role l.sender = .e00) :
    mainSpec i l ∈ links :=
  mem_links_of i hl (List.mem_append_right _ (by rw [if_pos he]; exact List.mem_singleton_self _))

theorem deliver_mem (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i.val]'i.isLt).bgpLinks)
    (hd : dist (role i) = dist (role l.sender) + 1) : deliverSpec i l ∈ links :=
  mem_links_of i hl (List.mem_append_left _
    (List.mem_append_right _ (by rw [if_pos hd]; exact List.mem_singleton_self _)))

/-- A route of an interface other than `edge0_0`'s is a BGP route. -/
theorem isBgp_of_learned {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (hx : Iface ρ x) :
    x.isBgpRoute = true := by
  have hl : Learned (dist ρ) (shape ρ) x := by
    cases ρ <;> first | exact absurd rfl hρ | exact hx
  obtain ⟨a, ha, -, -, -, -, -, -, hg, -⟩ := hl
  simp [Route.isBgpRoute, ha, hg]

theorem table_links : table.links = links := rfl

theorem config_of_get? {n : Nat} {k : Router} (hk : network.routers[n]? = some k) :
    k.config = configAt snapshot n := by
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  exact config_eq ⟨n, h⟩

/-- What a neighbor sends, imported, keeps the interface. -/
theorem send_ok (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i.val]'i.isLt).bgpLinks) (hs : l.sender < network.size)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (P i) k l.session.reverse (network.routers[i.val]'i.isLt).config l.session x := by
  have hkc : k.config = configAt snapshot l.sender := config_of_get? hk
  rw [config_eq i]
  have hn : x.network = FatTree.dst := inBlock_iff.mp hin
  have hvc := linksOk (keepSpec i l) (by rw [table_links]; exact keep_mem i hl)
  refine @sendFitsP_of_main blk (P i) k (configAt snapshot l.sender) (configAt snapshot i) l.session x hkc ?_ ?_
  · cases hxb : x.bgp with
    | none => exact triple_bgp_none hxb
    | some a =>
      have ht := hvc x (fun p hp => by cases hp; exact hn)
        (by simp only [table, Pre, keepSpec]; exact ⟨hx, a, hxb⟩)
      refine triple_weaken' ht (fun o ho z hz => by
        simp only [table, Post, keepSpec] at ho; exact (ho z hz).1) (fun _ _ => trivial)
  · intro hnb
    by_cases he : role l.sender = .e00
    · have hx' : Iface .e00 x := he ▸ hx
      have hb : x.bgp = none := by
        cases hxb : x.bgp with
        | none => rfl
        | some a =>
          have := (hx'.2 a hxb).1
          simp [Route.isBgpRoute, hxb, this] at hnb
      obtain ⟨hg, hm⟩ := hx'.1 hb
      refine ⟨hg, ?_⟩
      have ht := linksOk (mainSpec i l) (by rw [table_links]; exact main_mem i hl he) x (fun p hp => by cases hp; exact hn)
        (by simp only [table, Pre, mainSpec]; exact ⟨hb, hg, hm⟩)
      exact triple_weaken' ht (fun o ho z hz => by
        simp only [table, Post, mainSpec] at ho; exact (ho z hz).1) (fun _ _ => trivial)
    · rw [isBgp_of_learned he hx] at hnb
      cases hnb

theorem facts_parts (i : Fin network.size) :
    let r := network.routers[i.val]'i.isLt
    r.index = i.val ∧
    (r.base.all fun y => !blk y.network ||
      (y.bgp.isNone && !y.generated && y.metric == 0 && role i == .e00)) = true ∧
    r.conditionalStatics.isEmpty = true ∧ r.vrf.generatedRoutes.isEmpty = true ∧
    r.ospfLocal.isEmpty = true ∧ r.isisLocal1.isEmpty = true ∧ r.isisLocal2.isEmpty = true ∧
    r.ospf.isNone = true ∧ r.isis.isNone = true ∧ r.announcements.isEmpty = true ∧
    r.externalPeers.isEmpty = true ∧ r.ospfLinks.isEmpty = true ∧ r.isisLinks.isEmpty = true ∧
    (match r.bgp with
      | some p => p.aggregates.isEmpty && bgpOrigination r.config p == originList
      | none => false) = true ∧
    (r.bgpLinks.all fun l => !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && l.sender < network.size) = true ∧
    ((role i == .e00) == (i.val == 108)) = true := by
  have hf := facts i
  unfold routerFactsOf at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, _⟩, _⟩, h18⟩ := hf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  simp only [beq_iff_eq] at h18 ⊢
  exact h18

theorem role_e00_iff (i : Fin network.size) : role i = .e00 ↔ i.val = 108 := by
  have h := (facts_parts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  revert h
  generalize role i = ρ
  generalize i.val = n
  cases ρ <;> by_cases hn : n = 108 <;> simp [hn]

end FatTree.Plain.K12.Proof
