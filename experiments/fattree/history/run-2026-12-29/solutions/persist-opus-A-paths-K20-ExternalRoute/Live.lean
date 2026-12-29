import experiments.fattree.runs.trial.Step

/-!
# An update that finds a route

A router whose neighbor holds a route for the prefix, over a session every route of the class
crosses, selects a route (`step_route_link`); a core that receives an announcement selects
one (`step_route_ext`).
-/

namespace FT

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

theorem mem_mainRib_of_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The connected route of a session's subnet. -/
def ConnOk (r : Router) (ip : Ip) : Prop :=
  ∃ c ∈ r.base, c.nonRouting = false ∧ c.nonForwarding = false ∧ c.admin = 0 ∧ c.metric = 0 ∧
    ∃ len, ∃ h : len < 33, c.network = Prefix.make ip ⟨len, h⟩

theorem resolvable_of (r : Router) (ip : Ip) (hc : ConnOk r ip) (rest : Array Route) :
    Bgp.resolvable (Rib.ofRoutes (mainRib (r.base ++ rest))) ip = true := by
  obtain ⟨c, hc, hnr, hnf, ha, hm, len, hl, hnet⟩ := hc
  exact resolvable_mainRib (mem_mainRib_of_min (Array.mem_append_left _ hc) hnr ha hm) hnf hl hnet

theorem containsAs_false (fab asns : List Nat) (a : Nat) (hfab : a ∉ fab) (h64 : a ≠ 64500)
    (hasns : ∀ b ∈ asns, b < a) :
    Bgp.AsPath.containsAs ((fab ++ 64500 :: asns).map AsSet.single).toArray a = false := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_false]
  intro i hi
  simp only [List.getElem_toArray, List.getElem_map, Bgp.AsSet.contains, AsSet.single]
  simp only [List.size_toArray, List.length_map] at hi
  have hmem := List.getElem_mem (l := fab ++ 64500 :: asns) hi
  have hne : a ≠ (fab ++ 64500 :: asns)[i] := by
    intro he
    rw [← he] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hfab h
    · rcases List.mem_cons.mp h with h | h
      · exact h64 h
      · exact Nat.lt_irrefl _ (hasns _ h)
  rw [Array.contains_iff_mem]; simpa using hne

/-- What a session needs for every route of the class to cross it. -/
structure LinkLive (N : Network) (T : Tab) (t : Nat) (i : Nat) (r : Router) (l : BgpLink) :
    Prop where
  hs : l.sender < N.size
  down : dep N l.sender + 1 ≤ 2
  pass : linkB N.routers[l.sender].config l.session.reverse r.config l.session (rvOf T (dep N l.sender) t)
    (rvOf T (dep N l.sender + 1) t) (decide (0 < dep N l.sender)) true (Qlink (dep N i) (dep N l.sender))
    true = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  adv : l.session.reverse.advertiseInactive = true
  asn1 : l.session.localAs ∉ belowL N (dep N l.sender)
  asn2 : 4200000000 ≤ l.session.localAs
  asn3 : l.session.localAs ≠ l.session.reverse.localAs
  conn : ConnOk r l.session.reverse.localIp

set_option maxHeartbeats 4000000 in
theorem step_route_link (N : Network) (p : Prefix) (hp : FatTree.External p) (t : Nat)
    (T : Tab) (hT : tabOK T = true)
    (hok : ∀ (j : Nat) (hj : j < N.size), RouterOK N T t j N.routers[j])
    (i : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ k : Fin N.size, SInv N p t k (Y k))
    (x : Input) (st : RouterState) (hst : N.routers[i].step N.routers (N.states Y) x = .ok st)
    (rest : Array Route) (hfresh : (Y i).main = mainRib (N.routers[i].base ++ rest))
    (l : BgpLink) (hl : l ∈ N.routers[i].bgpLinks) (hlive : LinkLive N T t i N.routers[i] l)
    (z : Route) (hz : z ∈ (Y ⟨l.sender, hlive.hs⟩).bgpBest) (hzp : z.network = p) :
    ∃ b ∈ st.bgpBest, b.network = p := by
  have hri : RouterOK N T t i N.routers[i] := hok i i.2
  have hs := hlive.hs
  have hrk := hok l.sender hs
  obtain ⟨_, hfk, heb, hsc, hap, _, htok, _⟩ := hri.links l hl
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨bp, hbp, _⟩ := hri.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hYk : SInv N p t l.sender (Y ⟨l.sender, hs⟩) := hY ⟨l.sender, hs⟩
  obtain ⟨zb, zg, znr, zpath, zf⟩ := hYk z (Or.inr (Or.inl hz)) hzp
  have hdk := hlive.down
  have hrvE := rvok_of T hT _ hrk.regex _ t _ _ zpath
  have hpath' := pathOk_cons N t _ _ zpath _ (sender_in_below N i i.2 l hl _ (by omega)) htok hdk
  have hrvI := rvok_of T hT _ hri.regex _ t _ _ hpath'
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ z.asPath)
      l.session.localAs = false := by
    obtain ⟨fab, asns, hza, _, _, hfab, hasns, _⟩ := zpath
    rw [hza]
    have : #[AsSet.single l.session.reverse.localAs] ++ ((fab ++ 64500 :: asns).map AsSet.single).toArray =
        (((l.session.reverse.localAs :: fab) ++ 64500 :: asns).map AsSet.single).toArray := by simp
    rw [this]
    apply containsAs_false
    · intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact hlive.asn3 h
      · exact hlive.asn1 (hfab _ h).1
    · have := hlive.asn2; omega
    · intro b hb; have h1 := hlive.asn2; have h2 := (hasns b hb).2; exact Nat.lt_of_lt_of_le h2 h1
  obtain ⟨x', y, hex, him, cr, _⟩ := link_pass _ _ _ _ _ _ _ _ _ hlive.pass hfk hri.fmt heb hsc
    hlive.mode z zb zf (by rw [hzp]; exact hp) hrvE hrvI hloop
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [hri.index, states_lt N Y i i.2]
  have hks : N.states Y l.sender = Y ⟨l.sender, hs⟩ := states_lt N Y l.sender hs
  rw [hks] at hxs
  obtain ⟨bpk, hbpk, _⟩ := hrk.bgp
  have hx' := exports_mem_adv hxs hbpk hap hlive.adv hz hex
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) y = true := by
    unfold resolvedIn
    have hrv := resolvable_of _ _ hlive.conn rest
    rw [cr.nextHop, hold, hfresh]
    simp only [hrv, Bool.or_true]
  rw [← hks] at hxs
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs x' (by rw [hks] at hxs; exact hx') y him hres
  have hy'n : y'.network = p := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, cr.network, hzp]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main) (old := (N.states Y N.routers[i].index).bgp) hy'
  rw [Prod.ext_iff] at hsel
  simp only at hsel
  exact ⟨b, by rw [hsel.2]; exact hb, by rw [hbn, hy'n]⟩

/-- What a core needs to take the WAN's announcements. -/
def ExtLive (T : Tab) (t : Nat) (r : Router) : Prop :=
  ∀ e ∈ r.externalPeers, wanB r.config e.2 (rvOf T 0 t) false false Q0 true = true ∧
    4200000000 ≤ e.2.localAs ∧ ConnOk r e.1

theorem step_route_ext (N : Network) (p : Prefix) (hp : FatTree.External p) (t : Nat)
    (T : Tab) (hT : tabOK T = true)
    (hok : ∀ (j : Nat) (hj : j < N.size), RouterOK N T t j N.routers[j])
    (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Announced N p t i x) (hcore : FatTree.IsCore N i)
    (st : RouterState) (hst : N.routers[i].step N.routers (N.states Y) x = .ok st)
    (rest : Array Route) (hfresh : (Y i).main = mainRib (N.routers[i].base ++ rest))
    (hlive : ExtLive T t N.routers[i]) :
    ∃ b ∈ st.bgpBest, b.network = p := by
  have hri : RouterOK N T t i N.routers[i] := hok i i.2
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx3 hcore
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨bp, hbp, _⟩ := hri.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hfind : (N.routers[i].externalPeers.find? (·.1 == a.1)).isSome := by
    rw [Array.find?_isSome]
    exact ⟨e, he, by simp [hea]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hfind
  have he'm := Array.mem_of_find?_eq_some he'
  have he'1 : e'.1 = a.1 := by simpa using Array.find?_some he'
  obtain ⟨hwan, hlas, hconn⟩ := hlive e' he'm
  obtain ⟨_, hwanS⟩ := hri.ext e' he'm
  obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hdn, hex, hne, hna⟩ := hx2 a ha hap
  obtain ⟨network, asPath, comms, med, origin, hann⟩ := hx1 a ha
  obtain ⟨attrs, hb⟩ : ∃ attrs, a.2.bgp = some attrs := ⟨_, by rw [hann]; rfl⟩
  have hnh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
  have hf : Flags a.2 false false := ⟨hdn, hex, hne, hna⟩
  have hwc : WanClass t asns := by
    intro u h1 h8
    have := hcls u h1 h8
    unfold FatTree.InClass at this
    rw [hpath] at this
    exact this
  have hpok : PathOk (belowL N 0) t 0 a.2.asPath :=
    ⟨[], asns, by rw [hpath]; rfl, rfl, by omega, by simp, hasns, hwc⟩
  have hrv := rvok_of T hT _ hri.regex _ t _ _ hpok
  have hloop : Bgp.AsPath.containsAs attrs.asPath e'.2.localAs = false := by
    have : attrs.asPath = a.2.asPath := by simp [Route.asPath, hb]
    rw [this, hpath]
    have := containsAs_false [] asns e'.2.localAs (by simp) (by omega)
      (fun b hb => Nat.lt_of_lt_of_le (hasns b hb).2 hlas)
    simpa using this
  obtain ⟨y, hy⟩ := (wan_import _ e'.2 _ false false Q0 true hwan hri.fmt a.2 attrs hb a.1 hnh hf
    (by rw [hap]; exact hp) hrv).2 rfl hloop
  obtain ⟨⟨yn, _, _, _, _⟩, ynh, _⟩ := (wan_import _ e'.2 _ false false Q0 false hwanS hri.fmt a.2 attrs hb
    a.1 hnh hf (by rw [hap]; exact hp) hrv).1 y hy
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [hri.index, states_lt N Y i i.2]
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) y = true := by
    unfold resolvedIn
    rw [he'1] at hconn
    have hrv := resolvable_of _ _ hconn rest
    rw [ynh, hold, hfresh]
    simp only [hrv, Bool.or_true]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).1 a ha e' he' y hy hres
  have hy'n : y'.network = p := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, yn, hap]
  obtain ⟨b, hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main) (old := (N.states Y N.routers[i].index).bgp) hy'
  rw [Prod.ext_iff] at hsel
  simp only at hsel
  exact ⟨b, by rw [hsel.2]; exact hb', by rw [hbn, hy'n]⟩

end FT
