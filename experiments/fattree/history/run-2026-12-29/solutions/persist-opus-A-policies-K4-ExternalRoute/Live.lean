import experiments.fattree.runs.trial.Safety

/-!
# Liveness of one router's update
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning Company Company.Abs

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route} (hr : r ∈ ks.bgpBest)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The addresses a router must resolve: its neighbors' and its WAN peers'. -/
def peerIps (r : Router) : List Ip := r.bgpLinks.toList.map (·.session.remoteIp) ++ r.externalPeers.toList.map (·.1)

def connected (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && c.network == Prefix.make ip c.network.len

def resolveCheck (r : Router) : Bool := (peerIps r).all (connected r)

theorem routers_resolve : network.routers.all resolveCheck = true := by native_decide

def ResolveOK (r : Router) (x : RouterState) : Prop :=
  ∀ ip ∈ peerIps r, Bgp.resolvable (Rib.ofRoutes x.main) ip = true

theorem resolve_update {p : Prefix} {t s : Nat} (i : Fin network.size) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Announced network p t s i x) (hY : ∀ k : Fin network.size, PInv p t s (tierOf k.val) (Y k)) {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) x = .ok st) (hfwd : AllFwd st) :
    ResolveOK network.routers[i] st := by
  intro ip hip
  have hr := routers_resolve
  simp only [Array.all_eq_true'] at hr
  have hc := hr _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [resolveCheck, List.all_eq_true] at hc
  have hci := hc ip hip
  simp only [connected, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hci
  obtain ⟨c, hcb, hcnr, hcn⟩ := hci
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hfm := hfwd.tables.1
  rw [hmain] at hfm ⊢
  have hcb' : c ∈ network.routers[i].base := hcb
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hcb')))), rfl, hcnr⟩
  have hyf : y.nonForwarding = false := hfm y hy
  exact resolvable_mainRib hy hyf c.network.len.isLt (by rw [hyn, hcn]; rfl)

theorem nh_of_announced {p : Prefix} {t s : Nat} {i : Fin network.size} {x : Input}
    (hx : Announced network p t s i x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n', ap, cs, med, orig, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem fwd_of_announced {p : Prefix} {t s : Nat} {i : Fin network.size} {x : Input}
    (hx : Announced network p t s i x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨n', ap, cs, med, orig, h⟩ := hx.1 a ha
  rw [h]; rfl

/-- Over link `l` of router `j`, every good route of the sender gets through. -/
def LinkAccepts (p : Prefix) (t s : Nat) (j : Fin network.size) (l : BgpLink) : Prop :=
  ∃ k, network.routers[l.sender]? = some k ∧ k.bgp.isSome ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.advertiseInactive = true ∧
    ∀ r, Good p t s r → TierOK (tierOf l.sender) r → ∃ e z, Bgp.exportRoute k.config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute network.routers[j].config l.session e = .ok (some z) ∧ z.nextHop = .ip l.session.remoteIp

/-- Every announcement of `p` in order from a WAN peer of router `j` gets in. -/
def WanAccepts (p : Prefix) (t s : Nat) (j : Fin network.size) : Prop :=
  ∀ e ∈ network.routers[j].externalPeers, ∀ asPath comms med origin,
    InOrder t s (announcement e.1 p asPath comms med origin) →
    ∃ z, Bgp.importRoute network.routers[j].config e.2 (announcement e.1 p asPath comms med origin) = .ok (some z) ∧
      z.nextHop = .ip e.1

theorem has_after {p : Prefix} {d t s : Nat} (hd : InDest d p) (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (j : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Announced network p t s j x) (hY : ∀ k : Fin network.size, PInv p t s (tierOf k.val) (Y k))
    (hres : ResolveOK network.routers[j] (Y j))
    (hsrc : (IsGateway network j ∧ WanAccepts p t s j) ∨
      (∃ l ∈ network.routers[j].bgpLinks, LinkAccepts p t s j l ∧
        ∃ r ∈ (network.states Y l.sender).bgpBest, r.network = p)) :
    ∃ r ∈ (network.system.update j Y x).bgpBest, r.network = p := by
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨n', ap, cs, med, orig, h⟩ := hx.1 a ha
    rw [h]; rfl
  obtain ⟨st, hst, hupd⟩ := update_ok network routers_shape.2 j Y x hnh
  rw [hupd]
  have hsh := routerShape_of j
  simp only [routerShape, Bool.and_eq_true] at hsh
  obtain ⟨⟨⟨_, hbs⟩, _⟩, _⟩ := hsh
  obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hbs
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
  have hold : network.states Y network.routers[j].index = Y j := by
    rw [index_eq]; simp [Network.states]
  rw [hold] at hc hsel
  have hYs : ∀ k, PInv p t s (tierOf k) (network.states Y k) :=
    states_of (P := fun k x => PInv p t s (tierOf k) x) hY (fun k => inv_empty p t s _)
  obtain ⟨hext, hrecv⟩ := bgpCandidates_mem hc
  suffices h : ∃ y ∈ cands, y.network = p by
    obtain ⟨y, hy, hyp⟩ := h
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr) (main := Rib.ofRoutes (Y j).main)
      (old := (Y j).bgp) hy
    have hsel2 := congrArg Prod.snd hsel
    simp only at hsel2
    exact ⟨b, by rw [hsel2]; exact hb, by rw [hbn, hyp]⟩
  rcases hsrc with ⟨hgw, hwan⟩ | ⟨l, hl, ⟨k, hk, hkb, hadd, hadv, hacc⟩, r, hr, hrp⟩
  · -- The WAN announces `p` to a gateway.
    obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 hgw
    obtain ⟨n', asPath, comms, med, origin, ha2⟩ := hx.1 a ha
    have hn' : n' = p := by rw [← hap, ha2]; rfl
    subst hn'
    have hord := hx.2.1 a ha hap
    rw [ha2] at hord
    obtain ⟨e', he'⟩ : ∃ e', network.routers[j].externalPeers.find? (·.1 == a.1) = some e' := by
      cases hf : network.routers[j].externalPeers.find? (·.1 == a.1) with
      | some e' => exact ⟨e', rfl⟩
      | none =>
        have := Array.find?_eq_none.mp hf e he
        simp [hea] at this
    have he'1 : e'.1 = a.1 := by
      have := Array.find?_some he'; simpa using this
    have he'm := Array.mem_of_find?_eq_some he'
    obtain ⟨z, hz, hznh⟩ := hwan e' he'm asPath comms med origin (by rw [he'1]; exact hord)
    rw [he'1, ← ha2] at hz
    obtain ⟨y, hy, hyk⟩ := hext a ha e' he' z hz (by
      simp only [resolvedIn, hznh, he'1]
      have : a.1 ∈ peerIps network.routers[j] := by
        simp only [peerIps, List.mem_append, List.mem_map, Array.mem_toList_iff]
        exact Or.inr ⟨e', he'm, he'1⟩
      simp [hres _ this])
    refine ⟨y, hy, ?_⟩
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, ha2]; rfl
  · -- A neighbor offers `p` over an open link.
    have hrg := (hYs l.sender).2.1.2.1 r hr hrp
    obtain ⟨e, z, hexp, himp, hznh⟩ := hacc r hrg.1 hrg.2
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
    obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp hkb
    have hex := exports_mem' hxs hkp hadd hadv hr hexp
    obtain ⟨y, hy, hyk⟩ := hrecv l hl k hk xs hxs e hex z himp (by
      simp only [resolvedIn, hznh]
      have : l.session.remoteIp ∈ peerIps network.routers[j] := by
        simp only [peerIps, List.mem_append, List.mem_map, Array.mem_toList_iff]
        exact Or.inl ⟨l, hl, rfl⟩
      simp [hres _ this])
    refine ⟨y, hy, ?_⟩
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network himp).1, (exportRoute_network hexp).1, hrp]

section Runs

variable {n : Nat} (S : System n)

/-- After a time from which every update of router `j` yields a state satisfying `Q`, and an
update of `j`, the state of `j` satisfies `Q` forever. -/
theorem eventually_of_updates (ψ : Schedule n) (env : S.Env) (X : S.States) (j : Fin n)
    (hlive : ψ.Live j) (Q : S.State → Prop) (T : Nat)
    (hQ : ∀ s, T ≤ s → ψ.active (s + 1) j = true →
      Q (S.update j (fun k => S.run ψ env X (ψ.dataTime (s + 1) j k) k) (env (s + 1) j))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t j) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = t1 + k := ⟨t - t1, by omega⟩
  induction k with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
    rw [Nat.add_zero, hs, System.run]; rw [hs] at hact; simp only [hact, ↓reduceIte]
    exact hQ s (by omega) hact
  | succ k ih =>
    rw [← Nat.add_assoc, System.run]
    dsimp only
    split
    · rename_i h; exact hQ (t1 + k) (by omega) h
    · exact ih (by omega)

end Runs

/-! ## Over runs -/

section
variable {p : Prefix} {d t s : Nat} (hd : InDest d p) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
  (ψ : Schedule network.size) (hψ : ψ.Fair) (env : network.system.Env)
  (henv : ∀ τ i, Announced network p t s i (env τ i))
include hd hd1 hd4 hs1 hs3 henv

theorem inv_run : ∀ τ (i : Fin network.size), PInv p t s (tierOf i.val) (network.system.run ψ env network.init τ i) :=
  network.system.run_invariant_adm (Announced network p t s) (fun i x => PInv p t s (tierOf i.val) x) network.init
    (fun _ => inv_empty p t s _) (fun i Y x hx hY => pinv_update hd hd1 hd4 hs1 hs3 i Y x hx hY) ψ env henv

include hψ in
theorem resolve_eventually (j : Fin network.size) :
    ∃ T, ∀ τ, T ≤ τ → ResolveOK network.routers[j] (network.system.run ψ env network.init τ j) := by
  refine eventually_of_updates network.system ψ env network.init j (hψ.1 j) _ 0 ?_
  intro σ _ _
  have hY := fun k => inv_run hd hd1 hd4 hs1 hs3 ψ env henv (ψ.dataTime (σ + 1) j k) k
  have hx := henv (σ + 1) j
  obtain ⟨st, hst, hupd⟩ := update_ok network routers_shape.2 j _ _ (nh_of_announced hx)
  rw [hupd]
  have hsh := routerShape_of j
  simp only [routerShape, Bool.and_eq_true] at hsh
  have hYs : ∀ k, PInv p t s (tierOf k) (network.states (fun k => network.system.run ψ env network.init
      (ψ.dataTime (σ + 1) j k) k) k) :=
    states_of (P := fun k x => PInv p t s (tierOf k) x) hY (fun k => inv_empty p t s _)
  exact resolve_update j _ _ hx hY hst (step_fwd hst hsh.2 (fun k => (hYs k).1) (fwd_of_announced hx))

/-- A router whose source eventually always offers `p` eventually always has a route for `p`. -/
theorem has_eventually (j : Fin network.size) (hψ : ψ.Fair)
    (hsrc : (IsGateway network j ∧ WanAccepts p t s j) ∨
      (∃ l ∈ network.routers[j].bgpLinks, LinkAccepts p t s j l ∧ ∃ k : Fin network.size, k.val = l.sender ∧
        ∃ Tk, ∀ τ, Tk ≤ τ → ∃ r ∈ (network.system.run ψ env network.init τ k).bgpBest, r.network = p)) :
    ∃ T, ∀ τ, T ≤ τ → ∃ r ∈ (network.system.run ψ env network.init τ j).bgpBest, r.network = p := by
  obtain ⟨T1, hT1⟩ := resolve_eventually hd hd1 hd4 hs1 hs3 ψ hψ env henv j
  obtain ⟨ta, hta⟩ := hψ.2 j j T1
  -- The time after which the source is fresh.
  have hfresh : ∃ tb, ∀ σ, tb ≤ σ → ((IsGateway network j ∧ WanAccepts p t s j) ∨
      (∃ l ∈ network.routers[j].bgpLinks, LinkAccepts p t s j l ∧
        ∃ r ∈ (network.states (fun k => network.system.run ψ env network.init (ψ.dataTime σ j k) k) l.sender).bgpBest,
          r.network = p)) := by
    rcases hsrc with h | ⟨l, hl, hacc, k, hkl, Tk, hTk⟩
    · exact ⟨0, fun _ _ => Or.inl h⟩
    · obtain ⟨tb, htb⟩ := hψ.2 j k Tk
      refine ⟨tb, fun σ hσ => Or.inr ⟨l, hl, hacc, ?_⟩⟩
      have hlt : l.sender < network.size := hkl ▸ k.isLt
      have : network.states (fun k => network.system.run ψ env network.init (ψ.dataTime σ j k) k) l.sender =
          network.system.run ψ env network.init (ψ.dataTime σ j k) k := by
        obtain ⟨kv, hkv⟩ := k
        simp only at hkl; subst hkl
        simp only [Network.states, hkv, ↓reduceDIte]
        rfl
      rw [this]
      exact hTk _ (htb σ hσ)
  obtain ⟨tb, htb⟩ := hfresh
  refine eventually_of_updates network.system ψ env network.init j (hψ.1 j)
    (fun x => ∃ r ∈ x.bgpBest, r.network = p) (max ta tb) ?_
  intro σ hσ _
  exact has_after hd hd1 hd4 hs1 hs3 j _ _ (henv (σ + 1) j)
    (fun k => inv_run hd hd1 hd4 hs1 hs3 ψ env henv _ k)
    (hT1 _ (hta (σ + 1) (by omega))) (htb (σ + 1) (by omega))

end

end Company.Policies.K4
