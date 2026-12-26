import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Checks

/-!
# One router's update in the fat tree
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

theorem routerOk_of (v : Fin n) : routerOk v = true := by
  have h := routers_ok
  rw [List.all_eq_true] at h
  exact h v (List.mem_finRange v)

theorem index_ok : ((List.finRange n).all fun v => (routerAt network v).index == v.val) = true := by
  native_decide

theorem routerAt_index (v : Fin n) : (routerAt network v).index = v.val := by
  have h := index_ok
  rw [List.all_eq_true] at h
  simpa using h v (List.mem_finRange v)

theorem states_fin (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  unfold Network.states
  rw [dif_pos v.isLt]

theorem sys_update_gen (N : Network) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) :
    N.system.update v Y x = (routerAt N v).update N.routers (N.states Y) x := rfl

theorem sys_update (v : Fin n) (Y : Fin n → RouterState) (x : Input) :
    network.system.update v Y x = (routerAt network v).update network.routers (network.states Y) x :=
  sys_update_gen network v Y x

theorem update_cases (v : Fin n) (Y : Fin n → RouterState) (x : Input) :
    network.system.update v Y x = Y v ∨
      ∃ st, (routerAt network v).step network.routers (network.states Y) x = .ok st ∧
        network.system.update v Y x = st := by
  rw [sys_update]
  unfold Router.update
  split
  · rename_i st hst; exact .inr ⟨st, hst, rfl⟩
  · left; rw [routerAt_index, states_fin]

theorem mem_mainRib {rs : Array Route} {x : Route} (h : x ∈ mainRib rs) : x ∈ rs :=
  (Array.mem_filter.mp (mem_bestBy h)).1

/-- What a router sends comes from its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (h : k.exports ks s = .ok xs) (hrib : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {x : Route} (hx : x ∈ xs) : ∃ y ∈ ks.bgpBest, Bgp.exportRoute k.config s y = .ok (some x) := by
  unfold Router.exports at h
  cases hp : k.bgp with
  | none => simp [hp, pure, Except.pure] at h; subst h; simp at hx
  | some p =>
    simp only [hp] at h
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    rw [hgen] at h
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq, Array.foldl_empty] at h
    subst h
    obtain ⟨⟨y, y'⟩, hyp, zs, hzs, hxz⟩ := mem_collect hsent hx
    simp only [hadd, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hzs
    subst hzs
    simp only [List.mem_singleton, Array.mem_singleton] at hxz
    subst hxz
    unfold Router.exportPairs at hpairs
    simp only [hp, hrib, ↓reduceIte, hadd, Bool.false_eq_true] at hpairs
    obtain ⟨fromRib, hfr, hpairs⟩ := bind_ok hpairs
    simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
    subst hpairs
    have hyp' := Array.mem_toList_iff.mp hyp
    simp only [Array.append_empty] at hyp'
    obtain ⟨y0, hy0, ws, hws, hyw⟩ := mem_collect hfr hyp'
    split at hws
    · cases he : Bgp.exportRoute k.config s y0 with
      | error e => rw [he] at hws; simp [bind, Except.bind] at hws
      | ok o =>
        rw [he] at hws
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hyw
        | some e' =>
          simp only [Option.map_some, Option.toArray_some, Array.mem_singleton,
            Prod.mk.injEq] at hyw
          obtain ⟨rfl, rfl⟩ := hyw
          exact ⟨_, Array.mem_toList_iff.mp hy0, he⟩
    · simp [pure, Except.pure] at hws; subst hws; simp at hyw


theorem find_of_all {α : Type} {m : NameMap α} {q : α → Bool} (h : m.all (fun e => q e.2) = true)
    {name : String} {a : α} (hf : m.find? name = some a) : q a = true := by
  unfold NameMap.find? at hf
  obtain ⟨⟨k, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact Array.all_eq_true'.mp h _ (Array.mem_of_find?_eq_some hb)

/-- The facts `routerOk` checks, unpacked. -/
structure RFacts (v : Fin n) : Prop where
  fmt : useOutputAttributesFor (routerAt network v).config = false
  rfls : ∀ name l, (routerAt network v).config.routeFilterLists.find? name = some l → rflOk l = true
  rib : (routerAt network v).config.exportBgpFromBgpRib = true
  ann : (routerAt network v).announcements = #[]
  bgp : ∃ bp, (routerAt network v).bgp = some bp ∧ bp.aggregates = #[] ∧
    (Bgp.ribSettings bp).multipath = false
  stat : (routerAt network v).conditionalStatics = #[]
  gens : (routerAt network v).vrf.generatedRoutes = #[]
  ospf : (routerAt network v).ospf = none
  isis : (routerAt network v).isis = none
  fwd : fwdRouterB (routerAt network v) = true
  sess : ∀ l ∈ (routerAt network v).bgpLinks, sessOk l = true
  connL : ∀ l ∈ (routerAt network v).bgpLinks, ∃ b ∈ (routerAt network v).base,
    b.nonRouting = false ∧ b.network = Prefix.make l.session.remoteIp b.network.len
  connE : ∀ e ∈ (routerAt network v).externalPeers, ∃ b ∈ (routerAt network v).base,
    b.nonRouting = false ∧ b.network = Prefix.make e.1 b.network.len
  base : ∀ b ∈ (routerAt network v).base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  ext : (routerAt network v).externalPeers = #[] ∨ (isCoreB v = true ∧
    ∀ e ∈ (routerAt network v).externalPeers, 4200000000 ≤ e.2.localAs ∧ ∀ S ∈ allS,
      ∃ κ2, absImport (routerAt network v).config e.2.localEnd.af.importPolicy (kapW S) = some (some κ2) ∧
        agreeK κ2 (kap S 2) = true)

theorem rfacts (v : Fin n) : RFacts v := by
  have h := routerOk_of v
  simp only [routerOk, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Array.any_eq_true',
    Option.isNone_iff_eq_none, Array.isEmpty_iff, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfmt, hrfl⟩, hrib⟩, hann⟩, hbgp⟩, hstat⟩, hgens⟩, hospf⟩, hisis⟩, hfwd⟩,
    hsess⟩, hcl⟩, hce⟩, hbase⟩, hext⟩ := h
  refine ⟨hfmt, fun name l hl => find_of_all (q := rflOk) (Array.all_eq_true'.mpr hrfl) hl, hrib, hann,
    ?_, hstat, hgens, hospf, hisis, hfwd, hsess, ?_, ?_, ?_, ?_⟩
  · revert hbgp
    cases (routerAt network v).bgp with
    | none => simp
    | some bp => intro h; simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h; exact ⟨bp, rfl, h.1, h.2⟩
  · intro l hl
    obtain ⟨b, hb, h1, h2⟩ := hcl l hl
    exact ⟨b, hb, by simpa using h1, by simpa using h2⟩
  · intro e he
    obtain ⟨b, hb, h1, h2⟩ := hce e he
    exact ⟨b, hb, by simpa using h1, by simpa using h2⟩
  · intro b hb
    have := hbase b hb
    simpa [List.any_eq_true] using this
  · rcases hext with h | ⟨hc, h⟩
    · exact .inl h
    · refine .inr ⟨hc, fun e he => ⟨(h e he).1, fun S hS => ?_⟩⟩
      have := List.all_eq_true.mp (h e he).2 S hS
      revert this
      cases absImport (routerAt network v).config e.2.localEnd.af.importPolicy (kapW S) with
      | none => simp
      | some o => cases o with
        | none => simp
        | some κ2 => intro h; exact ⟨κ2, rfl, h⟩

end FatTree.Exits.K20.Trial
