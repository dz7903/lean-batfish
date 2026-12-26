import experiments.fattree.runs.trial.Facts

/-!
# The invariant: every router keeps the announced prefix within its interface

`KeepsBlockP` with block `(· == p)` and the interfaces of `Defs`, by `step_blockP`: each router
meets `BlockRouterP`, whose conditions on routes are the solver's triples of `Links`
(`keepAll`) and `Wan` (`wan_deliver_i`).
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- Whether tenant `t` is one the prefix is announced for. -/
def bt (S : List Nat) (t : Nat) : Bool := decide (t ∈ S)

/-- The interface of router `i`. -/
def Pi (S : List Nat) (i : Nat) : Route → Prop :=
  TierB i (bt S 1) (bt S 2) (bt S 3) (bt S 4) (bt S 5) (bt S 6) (bt S 7) (bt S 8)

/-- The block: the announced prefix. -/
def blk (p : Prefix) : Prefix → Bool := fun q => q == p

/-- What peers outside the network announce for `p`: an announcement in good order. -/
def Menu (p : Prefix) (S : List Nat) : Nat → Ip → Route → Prop := fun _ ip x =>
  (∃ asPath comms med origin, x = FatTree.announcement ip p asPath comms med origin) ∧ InOrder S x

theorem tier_bgp {i : Nat} {b1 b2 b3 b4 b5 b6 b7 b8 : Bool} {x : Route}
    (h : TierB i b1 b2 b3 b4 b5 b6 b7 b8 x) : x.isBgpRoute = true ∧ x.nonRouting = false := by
  unfold TierB at h
  split at h
  · obtain ⟨hg, hn, a, ha, _⟩ := h; simp [Route.isBgpRoute, ha, hg, hn]
  · split at h
    · obtain ⟨hg, hn, a, ha, _⟩ := h; simp [Route.isBgpRoute, ha, hg, hn]
    · obtain ⟨hg, hn, a, ha, _⟩ := h; simp [Route.isBgpRoute, ha, hg, hn]

theorem empty_all {α : Type} {a : Array α} (h : a.isEmpty = true) (f : α → Bool) : a.all f = true := by
  rw [Array.isEmpty_iff] at h; subst h; simp

/-! ## Announcements in good order -/

theorem containsAs_false {p : AsPath} (h : ∀ s ∈ p, ∀ a ∈ s.asns, a < 4200000000) {n : Nat}
    (hn : 4200000000 ≤ n) : Bgp.AsPath.containsAs p n = false := by
  cases hc : Bgp.AsPath.containsAs p n with
  | false => rfl
  | true =>
    exfalso
    simp only [Bgp.AsPath.containsAs, Array.any_eq_true', Bgp.AsSet.contains,
      Array.contains_iff_mem] at hc
    obtain ⟨s, hs, hm⟩ := hc
    have h2 : n < 4200000000 := h s hs n hm
    omega

theorem bool_of_iff {c : Bool} {P : Prop} [Decidable P] (h : c = true ↔ P) : c = decide P := by
  cases c <;> simp_all

theorem tenant_tag (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    tenantTag t = .standard (UInt32.ofNat (4266393600 + t)) := rfl

theorem bt_some {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) :
    (bt S 1 || bt S 2 || bt S 3 || bt S 4 || bt S 5 || bt S 6 || bt S 7 || bt S 8) = true := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
  obtain ⟨h1, h8⟩ := hS t ht
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bt, ht]

/-- What the solver's conditions on the WAN import ask of an announcement in good order. -/
theorem inOrder_facts {S : List Nat} {x : Route} {q : Prefix} {asPath : AsPath}
    {comms : CommunitySet} {med : Nat} {origin : OriginType} {pip : Ip}
    (hx : x = FatTree.announcement pip q asPath comms med origin) (ho : InOrder S x) :
    comms.contains (.standard 4260036609) = false ∧ comms.contains (.standard 4259840001) = false ∧
    comms.contains Bgp.noExport = false ∧ comms.contains Bgp.noAdvertise = false ∧
    Ten (bt S 1) (bt S 2) (bt S 3) (bt S 4) (bt S 5) (bt S 6) (bt S 7) (bt S 8) comms ∧
    NoAggrAs asPath ∧ NoEdgeAs asPath ∧ (∀ n, 4200000000 ≤ n → Bgp.AsPath.containsAs asPath n = false) := by
  subst hx
  obtain ⟨hten, hdown, hext, hnoe, hnoa, has⟩ := ho
  have hc : communitiesOf (FatTree.announcement pip q asPath comms med origin) = comms := rfl
  have hp : (FatTree.announcement pip q asPath comms med origin).asPath = asPath := rfl
  unfold ForTenants at hten
  rw [hc] at hten hdown hext hnoe hnoa
  rw [hp] at has
  have hT : ∀ t, 1 ≤ t → t ≤ 8 → comms.contains (.standard (UInt32.ofNat (4266393600 + t))) = bt S t :=
    fun t h1 h8 => bool_of_iff (tenant_tag t h1 h8 ▸ hten t h1 h8)
  have hca := fun n hn => containsAs_false has (n := n) hn
  refine ⟨hext, hdown, hnoe, hnoa, ⟨hT 1 (by omega) (by omega), hT 2 (by omega) (by omega),
    hT 3 (by omega) (by omega), hT 4 (by omega) (by omega), hT 5 (by omega) (by omega),
    hT 6 (by omega) (by omega), hT 7 (by omega) (by omega), hT 8 (by omega) (by omega)⟩, ?_, ?_, hca⟩
  · exact ⟨hca _ (by omega), hca _ (by omega), hca _ (by omega), hca _ (by omega), hca _ (by omega),
      hca _ (by omega), hca _ (by omega), hca _ (by omega)⟩
  · exact ⟨hca _ (by omega), hca _ (by omega), hca _ (by omega), hca _ (by omega), hca _ (by omega),
      hca _ (by omega), hca _ (by omega), hca _ (by omega)⟩

theorem or_and_not (a c m : UInt32) (h : (a ||| m) = (c ||| m)) : (a &&& ~~~m) = (c &&& ~~~m) := by
  apply UInt32.toBitVec_inj.mp
  have h' := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at h' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => BitVec.getLsbD x i) h'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not] at this ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hc : c.toBitVec.getLsbD i <;>
    cases hm : m.toBitVec.getLsbD i <;> simp_all

theorem line_contra (p : Prefix) (c m : UInt32) (l : Nat) (hl : l < 33) (hnm : netmask l = ~~~m)
    (hcm : (c &&& ~~~m) = c) (hk : Prefix.containsPrefix ⟨⟨c⟩, ⟨l, hl⟩⟩ p = false)
    (hc : (p.addr.bits ||| m) = (c ||| m)) (hlen : l ≤ p.len.val) : False := by
  have h := or_and_not _ _ _ hc
  rw [hcm] at h
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at hk
  rcases hk with hk | hk
  · exact hk (by simpa [Fin.le_def] using hlen)
  · exact hk (by simp only [hnm]; exact h)

theorem fabric_not (p : Prefix) (hp : External p) : fabricList.permits p = false := by
  unfold RouteFilterList.permits
  have hnone : fabricList.lines.find? (fun line => line.ipWildcard.containsIp p.addr &&
      line.lengthRange.contains p.len) = none := by
    rw [Array.find?_eq_none]
    intro line hl hc
    simp only [fabricList, Array.mem_def, List.mem_cons, List.mem_nil_iff, or_false] at hl
    simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    rcases hl with rfl | rfl | rfl | rfl
    · refine line_contra p 167772160 16777215 8 (by decide) (by decide) (by decide) ?_ hc.1 hc.2.1
      exact (show Prefix.make (.ofOctets 10 0 0 0) ⟨8, by decide⟩ = ⟨⟨167772160⟩, ⟨8, by decide⟩⟩ by decide) ▸
        hp _ (by simp [fabricBlocks])
    · refine line_contra p 2886729728 1048575 12 (by decide) (by decide) (by decide) ?_ hc.1 hc.2.1
      exact (show Prefix.make (.ofOctets 172 16 0 0) ⟨12, by decide⟩ = ⟨⟨2886729728⟩, ⟨12, by decide⟩⟩ by decide) ▸
        hp _ (by simp [fabricBlocks])
    · refine line_contra p 1681915904 4194303 10 (by decide) (by decide) (by decide) ?_ hc.1 hc.2.1
      exact (show Prefix.make (.ofOctets 100 64 0 0) ⟨10, by decide⟩ = ⟨⟨1681915904⟩, ⟨10, by decide⟩⟩ by decide) ▸
        hp _ (by simp [fabricBlocks])
    · refine line_contra p 3323068416 131071 15 (by decide) (by decide) (by decide) ?_ hc.1 hc.2.1
      exact (show Prefix.make (.ofOctets 198 18 0 0) ⟨15, by decide⟩ = ⟨⟨3323068416⟩, ⟨15, by decide⟩⟩ by decide) ▸
        hp _ (by simp [fabricBlocks])
  rw [hnone]


/-! ## The WAN import at the cores -/

theorem mem_single {α : Type} {a : Array α} [Inhabited α] (h : a.size = 1) {x : α} (hx : x ∈ a) :
    x = a[0]! := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  have : i = 0 := by omega
  subst this
  simp [getElem!_pos, h]

theorem wan_fits {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (k : Nat) (hk : 8 ≤ k ∧ k < 12) (ip : Ip) (s : Bgp.Session)
    (hmem : (ip, s) ∈ (network.routers[k]!).externalPeers) (x : Route) (hM : Menu p S k ip x) :
    ∃ z, Bgp.importRoute (cfg k) s x = .ok (some z) ∧ z.nextHop = .ip ip ∧ Pi S k z := by
  obtain ⟨⟨asPath, comms, med, origin, rfl⟩, ho⟩ := hM
  obtain ⟨h1, h2, h3, h4, ht, hx, hy, hca⟩ := inOrder_facts rfl ho
  have hfab := fabric_not p hp
  have hne' := bt_some hS hne
  have hk' : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · have hsz : (network.routers[8]!).externalPeers.size = 1 := by native_decide
    have hs : s = wan 8 := by unfold wan; rw [← mem_single hsz hmem]
    subst hs
    have hA : (wan 8).localAs = 4200100000 := by native_decide
    have hP : (wan 8).localEnd.af.importPolicy = some "FROM-WAN" := by native_decide
    have hI : Staged.ImportInfo.of (wan 8) = { isEbgp := true, localAs := 4200100000, remoteIp := ⟨3323068417⟩, admin := 20, rrClient := false } := by native_decide
    obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (wan_deliver_8 _ _ _ _ _ _ _ _ (wan 8) hA hP hI p asPath comms
      med origin ip hfab hne' h1 h2 h3 h4 ht hx hy (hca _ (by omega)))
    exact ⟨z, ho, hz.1, hz.2⟩
  · have hsz : (network.routers[9]!).externalPeers.size = 1 := by native_decide
    have hs : s = wan 9 := by unfold wan; rw [← mem_single hsz hmem]
    subst hs
    have hA : (wan 9).localAs = 4200100001 := by native_decide
    have hP : (wan 9).localEnd.af.importPolicy = some "FROM-WAN" := by native_decide
    have hI : Staged.ImportInfo.of (wan 9) = { isEbgp := true, localAs := 4200100001, remoteIp := ⟨3323068419⟩, admin := 20, rrClient := false } := by native_decide
    obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (wan_deliver_9 _ _ _ _ _ _ _ _ (wan 9) hA hP hI p asPath comms
      med origin ip hfab hne' h1 h2 h3 h4 ht hx hy (hca _ (by omega)))
    exact ⟨z, ho, hz.1, hz.2⟩
  · have hsz : (network.routers[10]!).externalPeers.size = 1 := by native_decide
    have hs : s = wan 10 := by unfold wan; rw [← mem_single hsz hmem]
    subst hs
    have hA : (wan 10).localAs = 4200100002 := by native_decide
    have hP : (wan 10).localEnd.af.importPolicy = some "FROM-WAN" := by native_decide
    have hI : Staged.ImportInfo.of (wan 10) = { isEbgp := true, localAs := 4200100002, remoteIp := ⟨3323068421⟩, admin := 20, rrClient := false } := by native_decide
    obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (wan_deliver_10 _ _ _ _ _ _ _ _ (wan 10) hA hP hI p asPath comms
      med origin ip hfab hne' h1 h2 h3 h4 ht hx hy (hca _ (by omega)))
    exact ⟨z, ho, hz.1, hz.2⟩
  · have hsz : (network.routers[11]!).externalPeers.size = 1 := by native_decide
    have hs : s = wan 11 := by unfold wan; rw [← mem_single hsz hmem]
    subst hs
    have hA : (wan 11).localAs = 4200100003 := by native_decide
    have hP : (wan 11).localEnd.af.importPolicy = some "FROM-WAN" := by native_decide
    have hI : Staged.ImportInfo.of (wan 11) = { isEbgp := true, localAs := 4200100003, remoteIp := ⟨3323068423⟩, admin := 20, rrClient := false } := by native_decide
    obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (wan_deliver_11 _ _ _ _ _ _ _ _ (wan 11) hA hP hI p asPath comms
      med origin ip hfab hne' h1 h2 h3 h4 ht hx hy (hca _ (by omega)))
    exact ⟨z, ho, hz.1, hz.2⟩


/-! ## Each router meets the block conditions -/

theorem sender_get {v : Fin network.size} {j : Nat} (hj : j < network.routers[v].bgpLinks.size) :
    senderOf v.val j = network.routers[v].bgpLinks[j].sender ∧
    sess v.val j = network.routers[v].bgpLinks[j].session := by
  have hj2 : j < network.routers[v.val].bgpLinks.size := by simpa using hj
  unfold senderOf sess
  rw [routers_get]
  simp [getElem!_pos, hj2]

theorem router_of {k : Router} {n : Nat} (hk : network.routers[n]? = some k) :
    ∃ h : n < network.size, k = network.routers[n]'h := by
  rw [Array.getElem?_eq_some_iff] at hk
  obtain ⟨h, rfl⟩ := hk
  exact ⟨h, rfl⟩

theorem send_fits {S : List Nat} (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (k : Router) (hk : network.routers[l.sender]? = some k) (x : Route) (hx : Pi S l.sender x) :
    ∀ blk, SendFitsP blk (Pi S v.val) k l.session.reverse network.routers[v].config l.session x := by
  intro blk
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hl
  obtain ⟨hs, hss⟩ := sender_get hj
  have hv20 : v.val < 20 := by have := v.isLt; have := size_eq; omega
  have hj' : j < (network.routers[v.val]!).bgpLinks.size := by rw [routers_get]; exact hj
  have ht := keepAll _ _ _ _ _ _ _ _ v.val j hv20 hj' x (by rw [hs]; exact hx)
  obtain ⟨hlt, rfl⟩ := router_of hk
  rw [hs, hss] at ht
  rw [cfg_eq v]
  exact sendFitsP_of_bgp (cfg_eq ⟨_, hlt⟩) (tier_bgp hx).1 ht

theorem blockRouter {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (v : Fin network.size) :
    BlockRouterP network (blk p) (Pi S) (Menu p S) network.routers[v] := by
  have hidx := f_idx v
  have hlinks := f_links v
  have hospf := f_ospf v
  have hisis := f_isis v
  have he := f_ext v
  simp only [Fin.getElem_fin] at hidx hlinks hospf hisis he ⊢
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.isEmpty_iff] at hlinks
  refine ⟨?_, empty_all (f_statics v) _, empty_all (f_gen v) _, empty_all (f_ospfLocal v) _,
    empty_all (f_isisLocal1 v) _, empty_all (f_isisLocal2 v) _, ?_, ?_, ?_⟩
  · intro y hy hin
    exfalso
    have hb := f_base v
    simp only [Fin.getElem_fin] at hb
    rw [Array.all_eq_true'] at hb
    obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp (hb y hy)
    have hyp : y.network = p := by simpa [InBlock, blk] using hin
    rw [hyp, hp q hq] at hc
    cases hc
  · unfold OspfOwnP
    rw [Option.isNone_iff_eq_none] at hospf
    simp [hospf]
  · unfold IsisOwnP
    rw [Option.isNone_iff_eq_none] at hisis
    simp [hisis]
  refine ⟨empty_all (f_ann v) _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have h := f_bgp v
    simp only [Fin.getElem_fin] at h
    rw [hq] at h
    simp only [Bool.and_eq_true] at h
    exact empty_all h.1 _
  · intro q _ name mech _ pol _ x hx _ y hy
    rw [redistribute_bgpRoute (tier_bgp hx).1] at hy
    cases hy
  · intro ip s hmem x hM _ y hy _
    rw [hidx] at hM ⊢
    split at he
    · rename_i hcore
      obtain ⟨z, hz, _, hPz⟩ := wan_fits hp hS hne v.val hcore ip s (by rw [routers_get]; exact hmem) x hM
      have hc := cfg_eq v
      simp only [Fin.getElem_fin] at hc
      rw [hc, hz] at hy
      cases hy
      exact hPz
    · rw [Array.size_eq_zero_iff] at he
      rw [he] at hmem
      simp at hmem
  · intro l hl k _
    exact (hlinks l hl).1.2
  · intro l hl k _
    rw [(hlinks l hl).2]
    simp
  · intro l hl k hk x hx _
    rw [hidx]
    exact send_fits v l hl k hk x hx _

end FatTree.Exits.K4.Trial
