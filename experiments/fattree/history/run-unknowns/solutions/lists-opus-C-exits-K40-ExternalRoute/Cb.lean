import experiments.fattree.runs.trial.Graph

/-! The verification conditions of the CB-graph, on one router's update. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree Std.WP LeanBatfish.Smt
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network snapshot

section
variable {p : Prefix} (hp : External p) {S : List Nat} (hvc : TableOk) (hvc2 : TableOk2)

/-- What the WAN announces is within the menu, and has a next hop. -/
theorem adm_facts {v : Fin N.size} {x : Input} (hx : Announced N p S [] v x) :
    (∀ a ∈ x, a.2.nextHopIp?.isSome = true) ∧ (∀ a ∈ x, InBlock (blk p) a.2 → Menu S v.val a.1 a.2) := by
  refine ⟨fun a ha => ?_, fun a ha hin => ?_⟩
  · obtain ⟨net, asPath, comms, med, origin, he⟩ := hx.1 a ha
    rw [he]; rfl
  · have hn : a.2.network = p := by simpa [InBlock, blk] using hin
    exact ⟨hx.2.1 a ha hn, hx.1 a ha⟩

theorem states_keeps {Y : N.system.States} (hY : ∀ w : Fin N.size, KeepsBlockP (blk p) (Pi S w.val) (Y w)) :
    ∀ k, KeepsBlockP (blk p) (Pi S k) (N.states Y k) := by
  intro k
  unfold Network.states
  by_cases h : k < N.size
  · simp only [h, ↓reduceDIte]; exact hY ⟨k, h⟩
  · simp only [h, ↓reduceDIte]; exact keepsBlockP_empty

theorem states_self (Y : N.system.States) (v : Fin N.size) : N.states Y N.routers[v].index = Y v := by
  rw [(facts v).index]
  unfold Network.states
  simp only [v.isLt, ↓reduceDIte]
  rfl

include hp hvc hvc2 in
/-- An update keeps the invariant. -/
theorem step_keeps {v : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X x = .ok st) (hX : ∀ k, KeepsBlockP (blk p) (Pi S k) (X k))
    (hin : ∀ a ∈ x, InBlock (blk p) a.2 → Menu S v.val a.1 a.2) :
    KeepsBlockP (blk p) (Pi S v.val) st := by
  have := step_blockP h (blockRouter hp S hvc hvc2 v) (hX _) (by rw [(facts v).index]; exact hin)
    (fun l _ => hX _) (fun l _ => hX _) (fun l _ => hX _)
  rwa [(facts v).index] at this

theorem mem_of_mainRib {rs : Array Route} {m : Route} (h : m ∈ mainRib rs) : m ∈ rs := by
  unfold mainRib LeanBatfish.bestBy at h
  have h1 := mem_dedup h
  exact (Array.mem_filter.mp (Array.mem_filter.mp h1).1).1

theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

include hp hvc hvc2 in
/-- **After an update with a candidate for the prefix**, the router selects a route for it, active
in its main RIB. -/
theorem selects_after {v : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X x = .ok st) (hX : ∀ k, KeepsBlockP (blk p) (Pi S k) (X k))
    (hin : ∀ a ∈ x, InBlock (blk p) a.2 → Menu S v.val a.1 a.2)
    (hcand : ∀ bp cands, N.routers[v].bgp = some bp →
      N.routers[v].bgpCandidates N.routers bp X (X N.routers[v].index)
        (Rib.ofRoutes (X N.routers[v].index).main) x = .ok cands → ∃ y ∈ cands, y.network = p) :
    ∃ m ∈ st.bgpBest, m.network = p ∧ (Rib.ofRoutes st.main).isActive m = true := by
  have hst := step_keeps hp hvc hvc2 h hX hin
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨bp, hbp, _, hmp⟩ := (facts v).bgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyn⟩ := hcand bp cands hbp hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd heq; simp only at this; rw [this]; exact hb
  have hbin : InBlock (blk p) b := by simp [InBlock, blk, hbn, hyn]
  have hPb : Pi S v.val b := (Every.ofKeepsP hst).2.2.1 b hb' hbin
  have hbnr : b.nonRouting = false := hPb.1.1.2.1
  have hbase : N.routers[v].base.all (outsideB (blk p) ·.network) = true := by
    rw [Array.all_eq_true']
    intro y hy
    have := base_outside hp v y hy
    simpa [outsideB, InBlock] using this
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP h (blockRouter hp S hvc hvc2 v) hbase (hX _)
    (fun l _ => hX _) (fun l _ => hX _)
  rw [hbp] at hmain
  simp only [exposed_single hmp] at hmain
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    (p := p) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩),
      by rw [hbn, hyn], hbnr⟩
  have hmrs := mem_of_mainRib hm
  rcases Array.mem_append.mp hmrs with ho | hf
  · exact absurd (by simp [InBlock, blk, hmn]) (hothers m ho)
  · refine ⟨m, (Array.mem_filter.mp hf).1, hmn, ?_⟩
    rw [hmain]
    exact isActive_mainRib hm

theorem mem_mainRib_zero {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    (ha : y.admin = 0) (hm : y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  apply mem_dedup_of_mem
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩
  simp [Array.all_eq_true', Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem conn_after_gen {r : Router} {net : Array Router} {X : Nat → RouterState} {x : Input}
    {st : RouterState} (h : r.step net X x = .ok st) {ip : Ip} (hc : connFor r ip = true) :
    Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  simp only [connFor, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨y, hy, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩⟩ := hc
  rw [hmain]
  refine resolvable_mainRib (r := y) (mem_mainRib_zero ?_ hnr ha hm) hnf y.network.len.isLt ?_
  · simp [hy]
  · exact hnet

/-- After any update, the main RIB resolves the neighbors' addresses. -/
theorem conn_after {v : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X x = .ok st) : Q p v .conn st :=
  fun ip hip => conn_after_gen h ((facts v).conn ip hip)

theorem nbr_link {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    l.session.remoteIp ∈ nbrIps N.routers[v] :=
  List.mem_append_left _ (List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩)

theorem nbr_ext {v : Fin N.size} {e : Ip × Bgp.Session} (he : e ∈ N.routers[v].externalPeers) :
    e.1 ∈ nbrIps N.routers[v] :=
  List.mem_append_right _ (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr he, rfl⟩)

theorem find_ip {α : Type} {xs : Array (Ip × α)} {e : Ip × α} (he : e ∈ xs) {ip : Ip} (hea : e.1 = ip) :
    ∃ e', xs.find? (·.1 == ip) = some e' := by
  have hsome : (xs.find? (·.1 == ip)).isSome := by
    rw [Array.find?_isSome]; exact ⟨e, he, by simp [hea]⟩
  exact Option.isSome_iff_exists.mp hsome

theorem tier_core {M : Network} {i : Fin M.size} {c : Nat} (h1 : M.routers[i].config = configAt snapshot c)
    (h2 : tier (configAt snapshot c).hostname = some (tierOf (configAt snapshot c).hostname))
    (h3 : isCoreB c = true) : IsCore M i := by
  unfold IsCore hostOf
  rw [h1, h2]
  simp only [isCoreB, beq_iff_eq] at h3
  rw [h3]

theorem resolved_of {m : Rib} {z : Route} {ip : Ip} (hz : z.nextHop = .ip ip)
    (hr : Bgp.resolvable m ip = true) : resolvedIn m z = true := by
  unfold resolvedIn; rw [hz]; simp [hr]

include hp hvc hvc2 in
/-- **The cores' CB-roots**: with the WAN's announcement, a core selects a route. -/
theorem core_update {c : Fin N.size} (hc : isCoreB c.val = true) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (Y : N.system.States) (x : Input) (hx : Announced N p S [] c x)
    (hY : ∀ w : Fin N.size, KeepsBlockP (blk p) (Pi S w.val) (Y w)) (hconn : Q p c .conn (Y c)) :
    Q p c .route (N.system.update c Y x) := by
  obtain ⟨hnh, hin⟩ := adm_facts hx
  obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_ok c Y x hnh
  rw [hup]
  have hcore : IsCore N c := tier_core (facts c).config (facts c).tierEq hc
  obtain ⟨a, ha, hanet, e, he, hea⟩ := hx.2.2 hcore (by simp)
  refine selects_after hp hvc hvc2 hst (states_keeps hY) hin ?_
  intro bp cands _ hcands
  obtain ⟨e', he'⟩ := find_ip he hea
  have he'm := Array.mem_of_find?_eq_some he'
  have he'1 : e'.1 = a.1 := by simpa using Array.find?_some he'
  have hmenu : Menu S c.val e'.1 a.2 := by
    rw [he'1]; exact hin a ha (by simp [InBlock, blk, hanet])
  obtain ⟨z, hz, hznh⟩ := wan_deliv hp hS hne c e'.1 e'.2 he'm a.2 hmenu hanet
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[c].index).main) z = true := by
    rw [states_self]
    exact resolved_of hznh (hconn _ (nbr_ext he'm))
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e' he' z hz hres
  refine ⟨y, hy, ?_⟩
  have h1 : y.network = z.network := congrArg Prod.fst hyk
  rw [h1, (Reasoning.importRoute_network hz).1, hanet]

theorem states_at (Y : N.system.States) {j : Nat} (h : j < N.size) : N.states Y j = Y ⟨j, h⟩ := by
  unfold Network.states
  simp only [h, ↓reduceDIte]
  rfl

theorem getElem?_router {j : Nat} (h : j < N.size) : N.routers[j]? = some N.routers[(⟨j, h⟩ : Fin N.size)] :=
  Array.getElem?_eq_getElem h

theorem noneOf_of {cs : CommunitySet} : ∀ {B : List Nat}, (∀ t ∈ B, cs.contains (cTen t) = false) →
    NoneOf cs B
  | [], _ => trivial
  | t :: ts, h => ⟨by rw [cTenL_eq]; exact h t (by simp), noneOf_of fun t' ht' => h t' (by simp [ht'])⟩

theorem shape_attrs {d : Bool} {r : Route} {S : List Nat} (hs : Shape d r)
    (ht : ∀ t ∈ tenants, ∃ a, r.bgp = some a ∧ a.communities.contains (cTen t) = decide (t ∈ S))
    (B : List Nat) (hB : ∀ t ∈ B, t ∈ tenants ∧ t ∉ S) :
    ∃ a, r.bgp = some a ∧ NoneOf a.communities B := by
  obtain ⟨_, _, a, ha, _⟩ := hs
  refine ⟨a, ha, noneOf_of fun t htB => ?_⟩
  obtain ⟨htm, htS⟩ := hB t htB
  obtain ⟨a', ha', hc⟩ := ht t htm
  rw [ha] at ha'; cases ha'
  rw [hc]; simp [htS]

include hp hvc hvc2 in
/-- **A CB-edge**: once the router above selects a route, the router below gets a candidate. -/
theorem edge_update {d : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[d].bgpLinks)
    (hj : l.sender < N.size) (hok : edgeOk (S.contains ·) d.val l = true)
    (Y : N.system.States) (x : Input) (hx : Announced N p S [] d x)
    (hY : ∀ w : Fin N.size, KeepsBlockP (blk p) (Pi S w.val) (Y w))
    (hsrc : Q p ⟨l.sender, hj⟩ .route (Y ⟨l.sender, hj⟩)) (hown : Q p d .conn (Y d)) :
    Q p d .route (N.system.update d Y x) := by
  obtain ⟨hnh, hin⟩ := adm_facts hx
  obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_ok d Y x hnh
  rw [hup]
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_iff_mem] at hok
  obtain ⟨⟨⟨_, _⟩, hdown⟩, hclosed⟩ := hok
  obtain ⟨b, hb, hbn, hact⟩ := hsrc
  have hPb : Pi S l.sender b :=
    (Every.ofKeepsP (hY ⟨l.sender, hj⟩)).2.2.1 b hb (by simp [InBlock, blk, hbn])
  have hlb : Lbl2.delivX (tierOf (configAt snapshot l.sender).hostname == 2) (closedOf l.sender d.val)
      (hardKey l.sender d.val) ∈
      labels2Of l.sender d.val := by
    simp only [labels2Of]
    rw [if_neg (by omega)]
    simp
  have ts2 := tier_le (configAt snapshot l.sender).hostname
  have hpre : XPre (.delivX (tierOf (configAt snapshot l.sender).hostname == 2)
      (closedOf l.sender d.val) (hardKey l.sender d.val)) b := by
    refine ⟨by rw [← isCoreB_eq]; exact hPb.1.1, hPb.2.1, ?_, shape_attrs hPb.1.1 hPb.1.2 _ fun t ht => ?_⟩
    · by_cases hc : tierOf (configAt snapshot l.sender).hostname = 2
      · simp only [hc, beq_self_eq_true]; exact hPb.2.2.1 (by simp [isCoreB, hc])
      · have h1 : tierOf (configAt snapshot l.sender).hostname = 1 := by omega
        simp only [hc, h1, beq_iff_eq]; exact hPb.2.2.2 h1
    · have := hclosed t ht
      exact ⟨by simpa using this.1, by simpa using this.2⟩
  have hh := holds_of_triple (vc2_of (hvc2 := hvc2) hl hlb b hpre)
  obtain ⟨z, hxz, hznh⟩ : ∃ z, LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot d.val)
      l.session b = .ok (some z) ∧ z.nextHop = .ip l.session.remoteIp := by
    revert hh
    cases LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot d.val) l.session b with
    | ok o =>
      intro hh
      simp only [Staged.Holds, XPost] at hh
      obtain ⟨z, rfl, hz⟩ := hh
      exact ⟨z, rfl, hz⟩
    | error m => intro hh; exact hh.elim
  obtain ⟨e, hexp, himp⟩ := ok_of_transfer hxz
  refine selects_after hp hvc hvc2 hst (states_keeps hY) hin ?_
  intro bp cands _ hcands
  have hk := getElem?_router hj
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨bpk, hbpk, _, _⟩ := (facts ⟨l.sender, hj⟩).bgp
  have hexs : e ∈ xs := by
    refine exports_mem (r := b) hxs hbpk ((facts d).links l hl).2.2.2.1 ?_ ?_ ?_
    · rw [states_at Y hj]; exact hb
    · rw [states_at Y hj]; exact hact
    · rw [(facts ⟨l.sender, hj⟩).config]; exact hexp
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[d].index).main) z = true := by
    rw [states_self]
    exact resolved_of hznh (hown _ (nbr_link hl))
  rw [← (facts d).config] at himp
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexs z himp hres
  refine ⟨y, hy, ?_⟩
  have h1 : y.network = z.network := congrArg Prod.fst hyk
  rw [h1, (Reasoning.importRoute_network himp).1, (Reasoning.exportRoute_network hexp).1, hbn]

end

end FatTree.Exits.K40.Sol
