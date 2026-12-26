import experiments.fattree.runs.trial.Facts

/-!
# Every candidate route for the prefix is good

The routes for `p` a router's BGP RIB is offered come from a neighbor's good route, through
the policies of the link (`linkSafe`), or from the WAN, through the import policy (`wanSafe`).
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree.Abs FatTree.Comm

theorem goodBits_congr {t : Option Nat} {A B : List Community}
    (h : ∀ c ∈ T, A.contains c = B.contains c) : goodBits t A = goodBits t B := by
  simp only [goodBits]
  rw [h externalTag (by decide), h Bgp.noExport (by decide), h Bgp.noAdvertise (by decide),
    h downTag (by decide)]

theorem tenantTag_mem {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) : tenantTag t ∈ tenantTags := by
  simp only [tenantTags, List.mem_map, List.mem_range]
  exact ⟨t - 1, by omega, by congr 1; omega⟩

theorem tenantTags_sub : ∀ c ∈ tenantTags, c ∈ T := by decide

theorem sameTenants_iff {P Q : List Community} (h : sameTenants P Q = true) {t : Nat}
    (h1 : 1 ≤ t) (h8 : t ≤ 8) : P.contains (tenantTag t) = Q.contains (tenantTag t) := by
  simp only [sameTenants, List.all_eq_true, beq_iff_eq] at h
  exact h _ (tenantTag_mem h1 h8)

/-- The tenants of a route, from its tracked communities. -/
theorem forTenants_of {S : List Nat} {r y : Route} {Q : List Community}
    (hr : ForTenants S r) (hy : ∀ c ∈ T, y.communities.contains c = Q.contains c)
    (hs : sameTenants (bitsOf r.communities) Q = true) : ForTenants S y := by
  intro t h1 h8
  have hT := tenantTags_sub _ (tenantTag_mem h1 h8)
  have e1 := hy _ hT
  have e2 := sameTenants_iff hs h1 h8
  rw [contains_bitsOf hT] at e2
  show y.communities.contains (tenantTag t) = true ↔ t ∈ S
  rw [e1, ← e2]
  exact hr t h1 h8

theorem good_of_bits {t : Option Nat} {y : Route} {Q : List Community}
    (hy : ∀ c ∈ T, y.communities.contains c = Q.contains c) (h : goodBits t Q = true) :
    goodBits t (bitsOf y.communities) = true := by
  rw [goodBits_congr (B := Q)]; exact h
  intro c hc; rw [contains_bitsOf hc, hy c hc]

theorem mem_asPath_cons {a : Nat} {path : AsPath} {s : AsSet}
    (h : s ∈ #[AsSet.single a] ++ path) : s = AsSet.single a ∨ s ∈ path := by
  simpa using h

theorem states_val (Y : network.system.States) (w : Fin network.size) :
    network.states Y w.val = Y w := by
  unfold Network.states; exact dif_pos w.isLt

theorem sender_fin {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := by
  have h := (rf v).links l hl
  simp only [linkStruct, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1

/-- A route for `p` learned from a neighbor is good. -/
theorem link_good {p : Prefix} {S : List Nat} {v : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {Y : network.system.States}
    (hY : ∀ w, Inv p S w (Y w)) {k : Router} (hk : network.routers[l.sender]? = some k)
    {xs : Array Route} (hxs : k.exports (network.states Y l.sender) l.session.reverse = .ok xs)
    {x0 : Route} (hx0 : x0 ∈ xs) {y : Route}
    (him : Bgp.importRoute network.routers[v].config l.session x0 = .ok (some y))
    (hyp : y.network = p) : Good S v y := by
  have hs := sender_fin hl
  obtain ⟨w, hw⟩ : ∃ w : Fin network.size, w.val = l.sender := ⟨⟨l.sender, hs⟩, rfl⟩
  have hkw : k = network.routers[w] := by
    rw [← hw] at hk; rw [Array.getElem?_eq_getElem w.isLt] at hk; exact (Option.some.inj hk).symm
  subst hkw
  have LS := (rf v).links l hl
  have SF := (rf v).safe l hl
  have Fw := rf w
  have hks : network.states Y l.sender = Y w := by
    rw [← hw]; exact states_val Y w
  rw [hks] at hxs
  simp only [linkStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at LS
  simp only [hk, Option.map_some, Option.getD_some] at LS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hebgp⟩, hadd⟩, _⟩, hgen⟩, hsc⟩, _⟩, hne⟩, hlocal⟩, hcoreAs⟩, _⟩, hag⟩, _⟩ := LS
  have hnet := (importRoute_network him).1
  obtain ⟨r0, hr0U, hr0in, hr0ex⟩ := exports_inBlock (block := fun n => n == p)
    (U := (Y w).bgpBest ++ (Y w).main) hxs (fun z hz _ => Array.mem_append_left _ hz)
    (fun z hz _ => Array.mem_append_right _ hz) hadd (by simp [hgen]) hx0
    (by show (x0.network == p) = true; simp [← hnet, hyp])
  have hr0p : r0.network = p := by simpa [InBlock] using hr0in
  have g0 : Good S w r0 := (hY w).2 r0 (by
    rcases Array.mem_append.mp hr0U with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)) hr0p
  have hex : Bgp.exportRoute network.routers[w].config l.session.reverse r0 = .ok (some x0) := by
    rcases hr0ex with h | ⟨h, _⟩
    · exact h
    · simp [Route.isBgpRoute, g0.bgp, g0.gen] at h
  have SF' := SF
  unfold linkSafe at SF'
  rw [hk] at SF'
  have hall := List.all_eq_true.mp SF' (bitsOf r0.communities) (bitsOf_mem _)
  have gb := g0.bits
  simp only [tierOf, hostOf] at gb
  simp only [gb, Bool.not_true, Bool.false_or] at hall
  split at hall
  · simp at hall
  · rename_i acc Q ht
    unfold transfer at ht
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨pe, hpe, pi, ⟨nm, hnm, hfind⟩, ⟨acc1, L1⟩, h1, ⟨acc2, L2⟩, h2, heq⟩ := ht
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hacc, hQ⟩ := heq
    have hebgp' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using hebgp
    have E := export_facts (P := bitsOf r0.communities) (fun c hc => (contains_bitsOf hc).symm)
      Fw.out hsc hebgp' hex hpe h1
    have I := import_facts (named := []) (by simp) E.2.1 (rf v).out him (by rw [hnm]; exact hfind) h2
    have hacc' : acc = true := by rw [← hacc, E.1, I.1]; rfl
    rw [hacc'] at hall
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨⟨hmr, hgood⟩, hsame⟩ := hall
    have hyQ : ∀ c ∈ T, y.communities.contains c = Q.contains c := by
      intro c hc; rw [I.2.1 c hc, ← hQ]
    have hpath : y.asPath = #[AsSet.single l.session.remoteAs] ++ r0.asPath := by
      rw [I.2.2.1, E.2.2.1]; rfl
    refine ⟨good_of_bits hyQ hgood, forTenants_of g0.tenants hyQ hsame, I.2.2.2.2.2.2, ?_, ?_, ?_⟩
    · rw [I.2.2.2.2.2.1, E.2.2.2.2.2.1, g0.gen]
    · intro htv; simp [mustReject, htv] at hmr
    · intro htv s hs a ha
      rw [hpath] at hs
      rcases hag with (h | htk) | h
      · exact absurd htv h
      · rcases mem_asPath_cons hs with rfl | hs
        · right
          simp [AsSet.single] at ha
          rw [ha]
          rcases hcoreAs with h | h
          · exact absurd htk h
          · exact h
        · left; exact g0.wan htk s hs a ha
      · rw [h, htv] at hmr; simp [mustReject] at hmr

/-- The value of the prefix list `FABRIC` on `n`. -/
def fabOf (c : Configuration) (n : Prefix) : Bool :=
  match c.routeFilterLists.find? "FABRIC" with
  | some l => l.permits n
  | none => false

theorem fabOf_named (c : Configuration) (n : Prefix) :
    ∀ nm b l, [("FABRIC", fabOf c n)].lookup nm = some b → c.routeFilterLists.find? nm = some l →
      l.permits n = b := by
  intro nm b l h1 h2
  by_cases hnm : nm = "FABRIC"
  · subst hnm
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h1
    subst h1
    simp [fabOf, h2]
  · have : (nm == "FABRIC") = false := by simpa using hnm
    simp [List.lookup, this] at h1

/-- A route for `p` learned from the WAN is good. -/
theorem wan_good {p : Prefix} {S : List Nat} {v : Fin network.size} {x : Input}
    (hadm : Announced network p S [] v x) {a : Ip × Route} (ha : a ∈ x) {e : Ip × Bgp.Session}
    (he : network.routers[v].externalPeers.find? (·.1 == a.1) = some e) {y : Route}
    (him : Bgp.importRoute network.routers[v].config e.2 a.2 = .ok (some y))
    (hyp : y.network = p) : Good S v y := by
  have hnet := (importRoute_network him).1
  have hio := hadm.2.1 a ha (hnet ▸ hyp)
  obtain ⟨net, path, comms, med, origin, ha2⟩ := hadm.1 a ha
  have hemem := Array.mem_of_find?_eq_some he
  have htv : tierOf v = some 2 := (rf v).extCore (by
    cases h : network.routers[v].externalPeers.isEmpty
    · rfl
    · rw [Array.isEmpty_iff] at h; rw [h] at hemem; simp at hemem)
  have W := (rf v).wan
  unfold wanSafe at W
  have We := Array.all_eq_true'.mp W e hemem
  split at We
  · simp at We
  rename_i pi hpi
  have hwb : wanBits (bitsOf a.2.communities) = true := by
    obtain ⟨_, hd, hx, hne, hna, _⟩ := hio
    simp only [wanBits, Bool.and_eq_true, Bool.not_eq_true']
    rw [contains_bitsOf (by decide), contains_bitsOf (by decide), contains_bitsOf (by decide),
      contains_bitsOf (by decide)]
    exact ⟨⟨⟨hx, hd⟩, hne⟩, hna⟩
  have Wp := List.all_eq_true.mp We (bitsOf a.2.communities) (bitsOf_mem _)
  simp only [hwb, Bool.not_true, Bool.false_or] at Wp
  have Wf := List.all_eq_true.mp Wp (fabOf network.routers[v].config a.2.network)
    (by cases fabOf network.routers[v].config a.2.network <;> simp)
  split at Wf
  · simp at Wf
  rename_i acc L habs
  have I := import_facts (fabOf_named _ _) (fun z hz => (contains_bitsOf hz).symm) (rf v).out him
    hpi habs
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at Wf
  have hacc := I.1
  obtain ⟨hW1, _⟩ := Wf
  rcases hW1 with h | ⟨hgood, hsame⟩
  · rw [hacc] at h; cases h
  refine ⟨good_of_bits I.2.1 (htv ▸ hgood), forTenants_of hio.1 I.2.1 hsame, I.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · rw [I.2.2.2.2.2.1, ha2]; rfl
  · intro _ s hs a' ha'
    rw [I.2.2.1] at hs
    exact hio.2.2.2.2.2 s hs a' ha'
  · intro h; rw [htv] at h; cases h

end FatTree.Exits.K4
