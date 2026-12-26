import experiments.fattree.runs.trial.Inv

/-!
# Liveness: routers reach their converged predicates

Generic in the network `N`. `Conn v st`: the main RIB resolves the addresses of `v`'s BGP
neighbors. `Has v st`: `v` has a best path for `p`, active in its main RIB, and good.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable (N : Network) (p : Prefix) (S : List Nat) (W : List (Fin N.size))

/-- The addresses of the BGP neighbors of `v`. -/
def nbrIps (v : Fin N.size) : List Ip :=
  (N.routers[v].bgpLinks.map (·.session.remoteIp)).toList ++
    (N.routers[v].externalPeers.map (·.1)).toList

def Conn (v : Fin N.size) (st : RouterState) : Prop :=
  ∀ ip ∈ nbrIps N v, Bgp.resolvable (Rib.ofRoutes st.main) ip = true

def Has (Good : Fin N.size → Route → Prop) (v : Fin N.size) (st : RouterState) : Prop :=
  ∃ r ∈ st.bgpBest, r.network = p ∧ (Rib.ofRoutes st.main).isActive r = true ∧ Good v r

/-- Every neighbor address has a connected route in the base routes. -/
def connCheck : Bool :=
  (List.finRange N.size).all fun v => (nbrIps N v).all fun ip =>
    N.routers[v].base.any fun b => !b.nonRouting && b.network == Prefix.make ip b.network.len

/-- The full invariant: good routes for `p`, and every route usable for forwarding. -/
def InvF (Good : Fin N.size → Route → Prop) (v : Fin N.size) (st : RouterState) : Prop :=
  InvOf N p Good v st ∧ AllFwd st

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem states_allFwd {Y : N.system.States} (h : ∀ w, AllFwd (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  by_cases hk : k < N.size
  · rw [states_eq N Y k hk]; exact h _
  · have : N.states Y k = {} := by unfold Network.states; exact dif_neg hk
    rw [this]; exact allFwd_empty

theorem announced_fwd {v : Fin N.size} {x : Input} (hx : Announced N p S W v x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨net, asPath, comms, med, origin, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem update_fwd (hc : stepCheck' N = true) (hf : ∀ v : Fin N.size, fwdRouterB N.routers[v] = true)
    (v : Fin N.size) (Y : N.system.States) (x : Input) (hx : Announced N p S W v x)
    (hY : ∀ w, AllFwd (Y w)) : AllFwd (N.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok' N hc v Y x (announced_nextHop N p S W hx)
  rw [hup]
  exact step_fwd hst (hf v) (states_allFwd N hY) (announced_fwd N p S W hx)

theorem conn_update' (hc : stepCheck' N = true)
    (hf : ∀ v : Fin N.size, fwdRouterB N.routers[v] = true) (hconn : connCheck N = true)
    (v : Fin N.size) (Y : N.system.States) (x : Input) (hx : Announced N p S W v x)
    (hY : ∀ w, AllFwd (Y w)) : Conn N v (N.system.update v Y x) := by
  have hfwd := update_fwd N p S W hc hf v Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_ok' N hc v Y x (announced_nextHop N p S W hx)
  rw [hup] at hfwd ⊢
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  intro ip hip
  have hb := List.all_eq_true.mp hconn v (List.mem_finRange v)
  have hb := List.all_eq_true.mp hb ip hip
  obtain ⟨b, hbm, hb⟩ := Array.any_eq_true'.mp hb
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨hnr, hnet⟩ := hb
  suffices key : ∀ rs, st.main = mainRib rs → b ∈ rs →
      Bgp.resolvable (Rib.ofRoutes st.main) ip = true from
    key _ hmain (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hbm)))))
  intro rs hrs hb
  obtain ⟨r', hr', hr'n⟩ := mainRib_nonempty ⟨b, hb, rfl, hnr⟩
  rw [← hrs] at hr'
  have hr'f : r'.nonForwarding = false := (AllFwd.tables hfwd).1 r' hr'
  rw [hrs] at hr' ⊢
  exact resolvable_mainRib hr' hr'f b.network.len.isLt (by rw [hr'n, hnet]; rfl)

theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

theorem main_mem_best {r : Router} {bp : BgpProcess} (hbp : r.bgp = some bp)
    (hm : (Bgp.ribSettings bp).multipath = false) {st : RouterState}
    {stat gens o i : Array Route} (hs : stat = #[]) (hg : gens = #[]) (ho : o = #[]) (hi : i = #[])
    {x : Route}
    (hx : x ∈ r.base ++ stat ++ gens ++ o ++ i ++
      (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) :
    x ∈ r.base ∨ x ∈ st.bgpBest := by
  simp only [hs, hg, ho, hi, hbp, exposed_single hm, Array.append_empty, Array.mem_append] at hx
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr (Array.mem_filter.mp hx).1

theorem offer_best {r : Router} {bp : BgpProcess} (hbp : r.bgp = some bp)
    (hm : (Bgp.ribSettings bp).multipath = false) {st : RouterState}
    {stat gens o i : Array Route} {x : Route} (hx : x ∈ st.bgpBest) (hnr : x.nonRouting = false) :
    x ∈ r.base ++ stat ++ gens ++ o ++ i ++
      (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting) := by
  simp only [hbp, exposed_single hm]
  exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hx, by simp [hnr]⟩)

/-- Good routes are routing routes. -/
def GoodNR (Good : Fin N.size → Route → Prop) : Prop := ∀ v r, Good v r → r.nonRouting = false

/-- After an update with a candidate for `p`, the router has a good, active best path. -/
theorem has_of_cand (Good : Fin N.size → Route → Prop) (hNR : GoodNR N Good) (hbase : BaseOk N p)
    (hc : stepCheck' N = true)
    (hmp : ∀ v : Fin N.size, ∀ bp, N.routers[v].bgp = some bp → (Bgp.ribSettings bp).multipath = false)
    (v : Fin N.size) (Y : N.system.States) (x : Input) (st : RouterState)
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st)
    (hinv : InvOf N p Good v st) (bp : BgpProcess) (hbp : N.routers[v].bgp = some bp)
    (cands : Array Route)
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings bp)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp cands)
    (y : Route) (hy : y ∈ cands) (hyp : y.network = p) : Has N p Good v st := by
  have hR := routerOk'_at N hc v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, -, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have : st.bgpBest = (selectBgp (Bgp.ribSettings bp)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
        cands).2 := by rw [← hsel]
    rw [this]; exact hb
  have hbp' : b.network = p := hbn.trans hyp
  have hgb := hinv b (Or.inr (Or.inl hb')) hbp'
  have hstat' : stat = #[] := by
    simp only [Router.activeStatics, hR.noStatics] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have hgens' : gens = #[] := by
    simp only [Router.generated, hR.noGenerated] at hgens
    simpa [pure, Except.pure] using hgens.symm
  have hospf' := ospf_res hR.noOspf hospf
  have hisis' := isis_res hR.noIsis hisis
  suffices key : ∀ rs, st.main = mainRib rs →
      (∀ z ∈ rs, z ∈ N.routers[v].base ∨ z ∈ st.bgpBest) → b ∈ rs → Has N p Good v st from
    key _ hmain (fun z hz => main_mem_best hbp (hmp v bp hbp) hstat' hgens' hospf' hisis' hz)
      (offer_best hbp (hmp v bp hbp) hb' (hNR v b hgb))
  intro rs hrs hsub hbrs
  obtain ⟨r', hr', hr'n⟩ := mainRib_nonempty ⟨b, hbrs, rfl, hNR v b hgb⟩
  have hr'p : r'.network = p := hr'n.trans hbp'
  rcases hsub r' (mem_mainRib hr') with hrb | hrb
  · exact absurd hr'p (hbase v r' hrb)
  · refine ⟨r', hrb, hr'p, ?_, hinv r' (Or.inr (Or.inl hrb)) hr'p⟩
    rw [hrs]; exact isActive_mainRib hr'

/-- Over an open link, a good route for `p` passes, and arrives with the neighbor's address as
next hop. -/
def TransferLive (Good : Fin N.size → Route → Prop) (OpenL : Fin N.size → BgpLink → Prop) :
    Prop :=
  ∀ (v : Fin N.size), ∀ l ∈ N.routers[v].bgpLinks, OpenL v l → ∀ (h : l.sender < N.size) (r : Route),
    r.network = p → Good ⟨l.sender, h⟩ r → ∃ e z,
      Bgp.exportRoute N.routers[l.sender].config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute N.routers[v].config l.session e = .ok (some z) ∧ z.network = p ∧
      z.nextHop = .ip l.session.remoteIp

theorem mem_nbrIps_link {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    l.session.remoteIp ∈ nbrIps N v := by
  unfold nbrIps
  exact List.mem_append_left _ (by simpa using ⟨l, hl, rfl⟩)

theorem down_edge' (Good : Fin N.size → Route → Prop) (OpenL : Fin N.size → BgpLink → Prop)
    (hTL : TransferLive N p Good OpenL) (hNR : GoodNR N Good) (hbase : BaseOk N p)
    (hc : stepCheck' N = true)
    (hsome : ∀ v : Fin N.size, N.routers[v].bgp.isSome = true)
    (hindex : ∀ v : Fin N.size, N.routers[v].index = v.val)
    (hmp : ∀ v : Fin N.size, ∀ bp, N.routers[v].bgp = some bp → (Bgp.ribSettings bp).multipath = false)
    (u v : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[v].bgpLinks) (hlu : l.sender = u.val)
    (hopen : OpenL v l) (Y : N.system.States) (x : Input) (hx : Announced N p S W v x)
    (hinvU : InvOf N p Good v (N.system.update v Y x))
    (hu : Has N p Good u (Y u)) (hconn : Conn N v (Y v)) :
    Has N p Good v (N.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok' N hc v Y x (announced_nextHop N p S W hx)
  rw [hup] at hinvU ⊢
  have hR := routerOk'_at N hc v
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (hsome v)
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hsl : l.sender < N.size := hlu ▸ u.isLt
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := by simp [hsl]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hYu : N.states Y l.sender = Y u := by
    rw [states_eq N Y l.sender hsl]; congr 1; exact Fin.ext hlu
  rw [hYu] at hxs
  obtain ⟨r, hr, hrp, hact, hgood⟩ := hu
  have hu' : u = ⟨l.sender, hsl⟩ := Fin.ext hlu.symm
  subst hu'
  obtain ⟨e, z, he, himp, hzp, hznh⟩ := hTL v l hl hopen hsl r hrp hgood
  obtain ⟨k, hk', hke⟩ := hR.bgpLinks l hl
  rw [hk] at hk'
  cases hk'
  obtain ⟨kbp, hkbp⟩ := Option.isSome_iff_exists.mp (hsome ⟨l.sender, hsl⟩)
  have hexp := exports_mem hxs hkbp hke.noAddPath hr hact he
  have hold : N.states Y N.routers[v].index = Y v := by
    rw [hindex v, states_eq N Y v.val v.isLt]
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, hold]
    simp only [Bool.or_eq_true]
    exact .inr (hconn _ (mem_nbrIps_link N hl))
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs
    (by rw [states_eq N Y l.sender hsl]; exact hxs) e hexp z himp hres
  have hyp : y.network = p := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzp]
  exact has_of_cand N p Good hNR hbase hc hmp v Y x st hst hinvU bp hbp cands hsel y hy hyp

/-- A core outside `W` imports a route for `p` from the WAN, with the peer's address as next
hop. -/
def WanLive (Good : Fin N.size → Route → Prop) : Prop :=
  ∀ c, IsCore N c → c ∉ W → ∀ x, Announced N p S W c x → ∃ a ∈ x, ∃ e,
    N.routers[c].externalPeers.find? (·.1 == a.1) = some e ∧ ∃ z,
      Bgp.importRoute N.routers[c].config e.2 a.2 = .ok (some z) ∧ z.network = p ∧
      z.nextHop = .ip e.1

theorem core_root' (Good : Fin N.size → Route → Prop) (hWL : WanLive N p S W Good)
    (hNR : GoodNR N Good) (hbase : BaseOk N p) (hc : stepCheck' N = true)
    (hsome : ∀ v : Fin N.size, N.routers[v].bgp.isSome = true)
    (hindex : ∀ v : Fin N.size, N.routers[v].index = v.val)
    (hmp : ∀ v : Fin N.size, ∀ bp, N.routers[v].bgp = some bp → (Bgp.ribSettings bp).multipath = false)
    (c : Fin N.size) (hcore : IsCore N c) (hW : c ∉ W) (Y : N.system.States) (x : Input)
    (hx : Announced N p S W c x) (hinvU : InvOf N p Good c (N.system.update c Y x))
    (hconn : Conn N c (Y c)) : Has N p Good c (N.system.update c Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok' N hc c Y x (announced_nextHop N p S W hx)
  rw [hup] at hinvU ⊢
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (hsome c)
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨a, ha, e, he, z, himp, hzp, hznh⟩ := hWL c hcore hW x hx
  have hold : N.states Y N.routers[c].index = Y c := by
    rw [hindex c, states_eq N Y c.val c.isLt]
  have hemem : e.1 ∈ nbrIps N c := by
    unfold nbrIps
    refine List.mem_append_right _ ?_
    exact Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨e, Array.mem_of_find?_eq_some he, rfl⟩)
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[c].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, hold]
    simp only [Bool.or_eq_true]
    exact .inr (hconn _ hemem)
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e he z himp hres
  have hyp : y.network = p := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzp]
  exact has_of_cand N p Good hNR hbase hc hmp c Y x st hst hinvU bp hbp cands hsel y hy hyp

end FatTree.Exits.K40.Trial
