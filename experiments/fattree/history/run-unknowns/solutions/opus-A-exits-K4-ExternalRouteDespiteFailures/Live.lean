import experiments.fattree.runs.trial.Safety

/-!
# Liveness of one update: a router gets a route for `p` from a neighbor that has one
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Bgp LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem selectBgp_unique {st : RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hxy : x.network = y.network) : x = y := by
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q', _, hq'⟩ := (selectBgp_best st main old cands).2 y hy
  have h1 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have h2 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq'))).2
  have : q = q' := by rw [← h1, ← h2, hxy]
  subst this
  rw [hq] at hq'; exact Option.some.inj hq'

/-- A state an update produced. -/
def WF (i : Fin network.size) (x : RouterState) : Prop :=
  x.main = mainRib (network.routers[i].base ++ x.bgpBest.filter (!·.nonRouting)) ∧
  ∀ a ∈ x.bgpBest, ∀ b ∈ x.bgpBest, a.network = b.network → a = b

theorem wf_step {i : Fin network.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers X x = .ok st) : WF i st := by
  obtain ⟨bp, hbp, _, _⟩ := (routerFacts i).bgp
  refine ⟨main_of_step hst, ?_⟩
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, _, hres⟩ := Router.bgpStep_cands hbp hbgp
  have h2 := congrArg Prod.snd hres
  simp only at h2
  intro a ha b hb hab
  rw [h2] at ha hb
  exact selectBgp_unique ha hb hab

/-- A best path for `p` of a state an update produced is active. -/
theorem active_of_wf {p : Prefix} (hp : External p) {i : Fin network.size} {x : RouterState}
    (hw : WF i x) {r : Route} (hr : r ∈ x.bgpBest) (hrp : r.network = p) (hnr : r.nonRouting = false) :
    (Rib.ofRoutes x.main).isActive r = true := by
  rw [hw.1]
  apply isActive_mainRib
  apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩)) hnr
  intro y hy hyn _
  rcases Array.mem_append.mp hy with hy | hy
  · exfalso
    obtain ⟨q, hq, hqc⟩ := (routerFacts i).base y hy
    rw [hyn, hrp, hp q hq] at hqc; cases hqc
  · exact hw.2 y (Array.mem_filter.mp hy).1 r hr hyn

theorem make_of_containsIp {q : Prefix} {ip : Ip} (h : q.containsIp ip = true) :
    q = Prefix.make ip q.len := by
  simp only [Prefix.containsIp, beq_iff_eq] at h
  cases q with
  | mk addr len =>
    simp only [Prefix.make, Prefix.mk.injEq, and_true]
    cases addr; simp_all

/-- An address on a connected subnet resolves in a main RIB an update produced, when every route
of it is usable. -/
theorem resolvable_of_wf {i : Fin network.size} {x : RouterState} (hw : WF i x)
    (hf : ∀ y ∈ x.main, y.nonForwarding = false) {ip : Ip}
    (hb : ∃ b ∈ network.routers[i].base, b.nonRouting = false ∧ b.nonForwarding = false ∧
      b.network.containsIp ip = true) :
    Bgp.resolvable (Rib.ofRoutes x.main) ip = true := by
  obtain ⟨b, hb, hnr, _, hc⟩ := hb
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := network.routers[i].base ++
    x.bgpBest.filter (!·.nonRouting)) ⟨b, Array.mem_append_left _ hb, rfl, hnr⟩
  rw [← hw.1] at hy
  have := hf y hy
  rw [hw.1] at hy ⊢
  exact resolvable_mainRib hy this b.network.len.isLt (by rw [hyn]; exact make_of_containsIp hc)

theorem containsAs_of_mem {p : AsPath} {seg : AsSet} {n : Nat} (hs : seg ∈ p) (hn : n ∈ seg.asns) :
    AsPath.containsAs p n = true := by
  simp only [AsPath.containsAs, Array.any_eq_true', AsSet.contains, Array.contains_iff_mem]
  exact ⟨seg, hs, hn⟩

/-- A link is *open* for `S`: a route for `S` crosses it. -/
def Open (S : List Nat) (i : Fin network.size) (l : BgpLink) : Prop :=
  ∃ hk : l.sender < network.size, ∃ a, crossing S i ⟨l.sender, hk⟩ l = some (some a)

set_option maxHeartbeats 2000000 in
/-- **One update over an open link.** -/
theorem live_link {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
    {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hk : l.sender < network.size) {a0 : Bits}
    (hopen : crossing S i ⟨l.sender, hk⟩ l = some (some a0))
    {Y : network.system.States} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) x = .ok st)
    (hYk : Inv p S ⟨l.sender, hk⟩ (Y ⟨l.sender, hk⟩)) (hwk : WF ⟨l.sender, hk⟩ (Y ⟨l.sender, hk⟩))
    (hrk : ∃ r ∈ (Y ⟨l.sender, hk⟩).bgpBest, r.network = p)
    (hwi : WF i (Y i)) (hfi : ∀ y ∈ (Y i).main, y.nonForwarding = false) :
    ∃ b ∈ st.bgpBest, b.network = p := by
  obtain ⟨_, F⟩ := linkFacts i hl
  have Ri := routerFacts i
  have Rk := routerFacts ⟨l.sender, hk⟩
  obtain ⟨bp, hbp, _, _⟩ := Ri.bgp
  obtain ⟨kp, hkp, _, _⟩ := Rk.bgp
  have hold : network.states Y network.routers[i].index = Y i := by
    rw [Ri.index]; exact states_eq Y i i.2
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hold] at hbgp
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨r', hr', hr'p⟩ := hrk
  have hg := hYk.1 r' hr' hr'p
  have hkget : network.routers[l.sender]? = some network.routers[(⟨l.sender, hk⟩ : Fin network.size)] := by
    simp [hk]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hkget
  rw [states_eq Y l.sender hk] at hxs
  obtain ⟨P, hP, hPok⟩ := F.exp
  obtain ⟨P', hP', hP'ok⟩ := F.imp
  have hc := F.cross S hS
  rw [hopen] at hc
  obtain ⟨_, has1, has2, has3, _, _⟩ := hc
  simp only [crossing, hP, hP'] at hopen
  split at hopen
  · cases hopen
  · cases hopen
  rename_i a habs
  split at hopen
  · cases hopen
  · cases hopen
  rename_i a' habs'
  -- the export
  have hloop1 : AsPath.containsAs r'.asPath (asOf i) = false := by
    apply containsAs_false
    intro seg hseg n hn heq
    rcases hg.2 seg hseg n hn with h | h
    · rw [heq] at h; exact absurd h (Nat.not_lt.mpr has1)
    · rw [heq] at h
      have := List.contains_iff_mem.mpr h
      rw [has2] at this; cases this
  have hpath : allowAsPathOut r'.asPath l.session.reverse.remoteAs
      l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = true := by
    have : l.session.reverse.remoteAs = asOf i := F.asIn
    rw [this]; exact allowAsPathOut_of hloop1 _
  obtain ⟨y, hy⟩ := export_ok hP hPok (x := r')
  obtain ⟨hna, hne⟩ := allS_ok S hS (downAt ⟨l.sender, hk⟩) true
  obtain ⟨e, he, heok, hepath, henh, henet⟩ :=
    (export_spec hg.1 (hr'p ▸ hp) Rk.cisco hP F.ebgpOut F.send hna hne hpath F.mode habs hy).2 rfl
  subst he
  have hact := active_of_wf hp hwk hr' hr'p hg.1.nr
  have hexm : e ∈ xs := exports_mem hxs hkp F.noAdd hr' hact hy
  -- the import
  have hloop2 : AsPath.containsAs e.asPath l.session.localAs = false := by
    rw [hepath, F.asIn]
    apply containsAs_false
    intro seg hseg n hn heq
    simp only [Array.mem_append, List.mem_toArray, List.mem_singleton] at hseg
    rcases hseg with rfl | hseg
    · simp [AsSet.single] at hn
      have : l.session.reverse.localAs = asOf ⟨l.sender, hk⟩ := F.asOut
      rw [hn, this] at heq
      exact has3 heq.symm
    · rw [containsAs_of_mem hseg (heq ▸ hn)] at hloop1; cases hloop1
  obtain ⟨yy, hyy⟩ := import_ok henh hP' hP'ok
  obtain ⟨w, hw, hwok, _, hwnh, hwnet⟩ :=
    (import_spec heok (henet ▸ hr'p ▸ hp) Ri.cisco henh hloop2 F.ebgpIn hP' habs' hyy).2 rfl
  subst hw
  have hres_w : resolvedIn (Rib.ofRoutes (Y i).main) w = true := by
    simp only [resolvedIn, hwnh, Bool.or_eq_true]
    exact Or.inr (resolvable_of_wf hwi hfi F.conn)
  obtain ⟨yc, hyc, hsk⟩ := (bgpCandidates_mem hcands).2 l hl _ hkget xs
    (by rw [states_eq Y l.sender hk]; exact hxs) e hexm w hyy hres_w
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hyc
  have h2 := congrArg Prod.snd hres
  simp only at h2
  refine ⟨b, by rw [h2]; exact hb, ?_⟩
  have : yc.network = w.network := congrArg Prod.fst hsk
  rw [hbn, this, hwnet, henet, hr'p]

/-- The candidates are computed only when every import from outside succeeds. -/
theorem bgpCandidates_external {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {a : Ip × Route} (ha : a ∈ input) {e : Ip × Bgp.Session}
    (he : r.externalPeers.find? (·.1 == a.1) = some e) :
    ∃ y, Bgp.importRoute r.config e.2 a.2 = .ok y := by
  unfold Router.bgpCandidates at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hext, _⟩ := bind_ok h
  obtain ⟨zs, hzs⟩ := collect_each hext (Array.mem_toList_iff.mpr ha)
  obtain ⟨ip, x⟩ := a
  simp only at hzs he
  rw [he] at hzs
  simp only [bind, Except.bind] at hzs
  split at hzs
  · cases hzs
  · exact ⟨_, ‹_›⟩

set_option maxHeartbeats 2000000 in
/-- **One update of a core that the WAN announces `p` to.** -/
theorem live_core {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
    {W : List (Fin network.size)} {i : Fin network.size} (hcore : tierOf i = 2)
    {Y : network.system.States} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) x = .ok st)
    (hx : Announced network p S W i x)
    (hin : ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ network.routers[i].externalPeers, e.1 = a.1)
    (hwi : WF i (Y i)) (hfi : ∀ y ∈ (Y i).main, y.nonForwarding = false) :
    ∃ b ∈ st.bgpBest, b.network = p := by
  have Ri := routerFacts i
  obtain ⟨bp, hbp, _, _⟩ := Ri.bgp
  have hold : network.states Y network.routers[i].index = Y i := by
    rw [Ri.index]; exact states_eq Y i i.2
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hold] at hbgp
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨a, ha, hap, e0, he0, he0a⟩ := hin
  cases hf : network.routers[i].externalPeers.find? (·.1 == a.1) with
  | none =>
    exfalso
    have := Array.find?_eq_none.mp hf e0 he0
    simp [he0a] at this
  | some e =>
    have he := Array.mem_of_find?_eq_some hf
    have hea : e.1 = a.1 := by simpa using Array.find?_some hf
    obtain ⟨hebgp, has, hconn, P, hP, hwan⟩ := Ri.ext hcore e he
    obtain ⟨b, hb, hbits⟩ := hwan S hS
    obtain ⟨yy, hyy⟩ := bgpCandidates_external hcands ha hf
    have hok := announce_ok hS (hx.1 a ha) (hx.2.1 a ha hap)
    have hpath : ∀ seg ∈ a.2.asPath, ∀ n ∈ seg.asns, n < 4200000000 := (hx.2.1 a ha hap).2.2.2.2.2
    have hloop : AsPath.containsAs a.2.asPath e.2.localAs = false :=
      containsAs_false fun seg hseg n hn => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpath seg hseg n hn) has)
    obtain ⟨net, asp, comms, med, origin, hann⟩ := hx.1 a ha
    have hnh : a.2.nextHop = .ip a.1 := by rw [hann]; rfl
    obtain ⟨w, hw, _, _, hwnh, hwnet⟩ :=
      (import_spec hok (hap ▸ hp) Ri.cisco hnh hloop hebgp hP hb hyy).2 rfl
    subst hw
    have hres_w : resolvedIn (Rib.ofRoutes (Y i).main) w = true := by
      simp only [resolvedIn, hwnh, Bool.or_eq_true]
      exact Or.inr (resolvable_of_wf hwi hfi (hea ▸ hconn))
    obtain ⟨yc, hyc, hsk⟩ := (bgpCandidates_mem hcands).1 a ha e hf w hyy hres_w
    obtain ⟨bb, hbb, hbbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hyc
    have h2 := congrArg Prod.snd hres
    simp only at h2
    refine ⟨bb, by rw [h2]; exact hbb, ?_⟩
    have : yc.network = w.network := congrArg Prod.fst hsk
    rw [hbbn, this, hwnet, hap]

end FatTree.Exits.K4.Trial
