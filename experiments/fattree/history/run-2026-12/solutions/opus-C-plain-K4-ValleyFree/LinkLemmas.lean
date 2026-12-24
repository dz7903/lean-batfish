import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Steps

/-!
# What the links carry, from the solver's verification conditions
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The destination as a block. -/
def block : Prefix → Bool := (· == dst)

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = dst := by
  simp [InBlock, block]

/-- The selected routes and `edge0_0`'s connected route. -/
def SS (a : Nat) (r : Route) : Prop := S a r ∨ (a = 0 ∧ r.bgp = none ∧ r.generated = false)

theorem role_cases (u : Nat) : role u = 0 ∨ role u = 1 ∨ role u = 2 ∨ role u = 3 ∨ role u = 4 := by
  unfold role; repeat' split
  all_goals simp

theorem role_eq_zero {u : Nat} (h : role u = 0) : u = 12 := by
  unfold role at h; repeat' split at h
  all_goals simp_all

theorem learned_of_short {d : Nat} {re : Regex} {r : Route} (h : Short d re r) : Learned d re r := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by omega, fun _ => h12⟩

theorem P_of_S {a : Nat} {r : Route} (h : S a r) : P a r := by
  match a with
  | 0 => exact Or.inr (Or.inl h)
  | 1 => exact learned_of_short h
  | 2 => exact learned_of_short h
  | 3 => exact learned_of_short h
  | _ + 4 => exact learned_of_short h

/-! ## The links' conditions -/

theorem mem_bgpLinks (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    (l.sender, v.val, l.session) ∈ bgpLinks := by
  unfold bgpLinks
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  rw [getElem?_pos network.routers v.val v.isLt]
  simp only [Option.map_some, Option.getD_some, List.mem_map]
  exact ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩

theorem spec0 (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := (0, role l.sender, role v.val) } : LinkSpec Label) ∈ linkSpecs :=
  List.mem_flatMap.mpr ⟨_, mem_bgpLinks v hl, by simp⟩

theorem spec1 (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h : role l.sender + 1 = role v.val) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := (1, role l.sender, role v.val) } : LinkSpec Label) ∈ linkSpecs :=
  List.mem_flatMap.mpr ⟨_, mem_bgpLinks v hl, by simp [h]⟩

theorem spec3 (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h : l.sender = 12) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := true,
       label := (3, role l.sender, role v.val) } : LinkSpec Label) ∈ linkSpecs :=
  List.mem_flatMap.mpr ⟨_, mem_bgpLinks v hl, by simp [h]⟩

theorem vc_of {sp : LinkSpec Label} (hsp : sp ∈ linkSpecs) (r : Route) (hr : r.network = dst)
    (hpre : Pre sp.label r) :
    Triple (xfer sp.main (configAt snapshot sp.sender) (configAt snapshot sp.receiver) sp.session r)
      True (Post sp.label sp.session.remoteIp) (Err sp.label) :=
  table_vc sp hsp r (fun p hp => by cases hp; exact hr) hpre

theorem sender_config (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    l.sender < network.size ∧ k.config = configAt snapshot l.sender := by
  have hlt : l.sender < network.size := by
    have := (link_parts v l (Array.mem_toList_iff.mpr hl)).1
    rw [size_eq]; exact this
  rw [getElem?_pos network.routers l.sender hlt, Option.some.injEq] at hk
  subst hk
  exact ⟨hlt, config_eq ⟨l.sender, hlt⟩⟩

/-- What a route arrives as over a link from the sender at `ip`. -/
def Arrived (Q : Route → Prop) (ip : Ip) (z : Route) : Prop :=
  Q z ∧ z.nextHop = .ip ip ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

theorem isBgp_of_learned {d : Nat} {re : Regex} {r : Route} (h : Learned d re r) :
    r.isBgpRoute = true := by
  obtain ⟨a, hb, _, hg, _⟩ := h
  simp [Route.isBgpRoute, hb, hg]

theorem isBgp_of_S {a : Nat} {r : Route} (h : S a r) : r.isBgpRoute = true := by
  match a with
  | 0 => obtain ⟨b, hb, _, hg, _⟩ := h; simp [Route.isBgpRoute, hb, hg]
  | 1 => exact isBgp_of_learned (learned_of_short h)
  | 2 => exact isBgp_of_learned (learned_of_short h)
  | 3 => exact isBgp_of_learned (learned_of_short h)
  | _ + 4 => exact isBgp_of_learned (learned_of_short h)

/-- **The interfaces are kept on each link**: what a neighbor sends of a route of its interface
arrives in the receiver's interface, from the neighbor's address. -/
theorem send_P (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (x : Route)
    (hx : P (role l.sender) x) (hin : InBlock block x) :
    SendFitsP block (Arrived (P (role v.val)) l.session.remoteIp) k l.session.reverse
      network.routers[v].config l.session x := by
  have hcu := (sender_config v hl hk).2
  rw [config_eq v]
  have hnet : x.network = dst := inBlock_iff.mp hin
  have h0 := vc_of (spec0 v hl) x hnet
  simp only at h0
  rcases role_cases l.sender with h | h | h | h | h
  · have hu := role_eq_zero h
    have hv1 : role v.val = 1 := (link_parts v l (Array.mem_toList_iff.mpr hl)).2.2.2.2 hu
    rw [h] at hx h0
    rcases hx with ⟨hb, hg, _⟩ | hloc | hlrn
    · refine sendFitsP_of_main hcu (triple_bgp_none hb) (fun _ => ⟨hg, ?_⟩)
      have ht := vc_of (spec3 v hl hu) x hnet ⟨hb, hg⟩
      simp only [h] at ht
      exact triple_mono ht (fun o ho z hz => ⟨P_of_S (ho z hz).1, (ho z hz).2⟩)
    · have ht := vc_of (spec1 v hl (by rw [h, hv1])) x hnet (by simp only [h]; exact hloc)
      simp only [h] at ht
      exact sendFitsP_of_bgp hcu (isBgp_of_S (a := 0) hloc)
        (triple_weaken ht (fun z hz => ⟨P_of_S hz.1, hz.2⟩))
    · exact sendFitsP_of_bgp hcu (isBgp_of_learned hlrn) (h0 hlrn)
  all_goals
    rw [h] at hx h0
    exact sendFitsP_of_bgp hcu (isBgp_of_learned hx) (h0 hx)

/-- **Selected routes go down the CB-edges**: what a neighbor one step closer to the destination
sends of the routes it selected arrives selected. -/
theorem send_S (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (hrole : role l.sender + 1 = role v.val)
    (x : Route) (hx : SS (role l.sender) x) (hin : InBlock block x) :
    SendFitsP block (Arrived (S (role v.val)) l.session.remoteIp) k l.session.reverse
      network.routers[v].config l.session x := by
  have hcu := (sender_config v hl hk).2
  rw [config_eq v]
  have hnet : x.network = dst := inBlock_iff.mp hin
  rcases hx with hs | ⟨h0, hb, hg⟩
  · have ht := vc_of (spec1 v hl hrole) x hnet hs
    exact sendFitsP_of_bgp hcu (isBgp_of_S hs) (triple_weaken ht (fun z hz => hz))
  · have hu := role_eq_zero h0
    refine sendFitsP_of_main hcu (triple_bgp_none hb) (fun _ => ⟨hg, ?_⟩)
    have ht := vc_of (spec3 v hl hu) x hnet (by simp only [h0]; exact ⟨hb, hg⟩)
    simp only [h0] at ht ⊢
    exact ht

/-- **Delivery**: a route a neighbor one step closer selected is exported and imported. -/
theorem deliver (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (hrole : role l.sender + 1 = role v.val)
    (x : Route) (hx : S (role l.sender) x) (hnet : x.network = dst) :
    ∃ e, Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      ∃ z, Bgp.importRoute network.routers[v].config l.session e = .ok (some z) ∧
        Arrived (S (role v.val)) l.session.remoteIp z := by
  have hcu := (sender_config v hl hk).2
  rw [config_eq v, hcu]
  exact through_of_triple (vc_of (spec1 v hl hrole) x hnet hx)

end FatTree.Plain.K4.Trial
