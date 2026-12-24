import experiments.fattree.runs.trial.Lemmas

/-! The safety invariant and what one update does, for the fat tree. -/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning LeanBatfish.Theory

variable {N : Network}

set_option linter.unusedSimpArgs false

/-- What the computation `allB` establishes. -/
structure Facts (N : Network) : Prop where
  step : N.stepCheck = true
  block : ∀ r ∈ N.routers, N.blockRouterCheck blk U (fun _ _ => #[]) r = true
  orig : ∀ us ∈ Utab, ∀ x ∈ us, (!blk x.network || fromOriginB x) = true
  live : ∀ r ∈ N.routers, liveB N r = true
  plain : ∀ r ∈ N.routers, plainB r = true
  origin : originB N = true
  wan : ∀ r ∈ N.routers, wanB r = true
  idx : ∀ i ∈ List.range N.size, (N.routers[i]?.map (·.index)) = some i

theorem facts_of (h : allB = true) : Facts network := by
  simp only [allB, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem wanShape_eq {st : Array Statement} (h : wanShape st = true) :
    ∃ rest, st = #[.ifThen (.matchPrefixSet (.named "INTERNAL"))
      #[.traceable #[.static .returnFalse]] rest] := by
  unfold wanShape at h
  split at h
  · rename_i n ts rest hst
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i inner hts
      split at h
      · rename_i hinner
        refine ⟨rest, ?_⟩
        rw [← Array.toArray_toList (xs := st), hst, ← Array.toArray_toList (xs := ts), hts,
          ← Array.toArray_toList (xs := inner), hinner]
      · cases h
    · cases h
  · cases h

theorem nh_of_open {i : Fin N.size} {x : Input} (hx : Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, he⟩ := hx a ha
  rw [he]
  rfl

theorem dst_of_blk {n : Prefix} (h : blk n = true) : n = FatTree.dst := by
  simpa [blk] using h

theorem check_menu {N : Network} {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {r : Router}
    (h0 : N.blockRouterCheck block U (fun _ _ => #[]) r = true)
    (hext : ∀ e ∈ r.externalPeers, ∀ x ∈ menu r.index e.1,
      fitsOpt block (U r.index) (Bgp.importRoute r.config e.2 x) = true) :
    N.blockRouterCheck block U menu r = true := by
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at h0 ⊢
  exact ⟨h0.1, ⟨h0.2.1.1, hext⟩, h0.2.2⟩

theorem wan_fits (F : Facts N) {r : Router} (hr : r ∈ N.routers) {e : Ip × Bgp.Session}
    (he : e ∈ r.externalPeers) (x : Route) :
    fitsOpt blk (U r.index) (Bgp.importRoute r.config e.2 x) = true := by
  unfold fitsOpt
  split
  · rename_i y hy
    cases hb : blk x.network
    · have := (importRoute_network hy).1
      simp [fitsB, this, hb]
    · exfalso
      have hw := F.wan r hr
      simp only [wanB, Array.all_eq_true'] at hw
      obtain ⟨ip, s⟩ := e
      have := hw (ip, s) he
      simp only at this hy
      split at this
      · rename_i P hP
        simp only [Bool.and_eq_true] at this
        obtain ⟨hs, hL⟩ := this
        split at hL
        · rename_i L hLe
          obtain ⟨rest, hrest⟩ := wanShape_eq hs
          exact import_reject r.config s x P rest L hP hrest hLe
            (by rw [dst_of_blk hb]; exact hL) y hy
        · cases hL
      · cases this
  · rfl

theorem idx_eq (F : Facts N) (i : Fin N.size) : N.routers[i].index = i.val := by
  have := F.idx i.val (List.mem_range.mpr i.isLt)
  simpa using this

theorem states_eq {Y : N.system.States} {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp only [Network.states, hk, ↓reduceDIte]; rfl

theorem inv_update (F : Facts N) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Open N i x) (hY : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k)) :
    KeepsBlock blk (U i) (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y x (nh_of_open hx)
  rw [heq]
  have hstates : ∀ k : Nat, KeepsBlock blk (U k) (N.states Y k) := by
    intro k; unfold Network.states
    by_cases hk : k < N.size
    · simp only [hk, ↓reduceDIte]; exact hY _
    · simp only [hk, ↓reduceDIte]; exact keepsBlock_empty
  have hr : N.routers[i] ∈ N.routers := Array.getElem_mem _
  have := step_block (menu := fun _ _ => x.map Prod.snd) hst
    (check_menu (F.block _ hr) (fun e he y _ => wan_fits F hr he y))
    (hstates _) (fun a ha _ => Array.mem_map.mpr ⟨a, ha, rfl⟩) (fun l _ => hstates _)
    (fun l _ => hstates _) (fun l _ => hstates _)
  rwa [idx_eq F i] at this

theorem inv_run (F : Facts N) (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, Open N i (env t i)) :
    ∀ t (i : Fin N.size), KeepsBlock blk (U i) (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (Open N) (fun i x => KeepsBlock blk (U i) x)
    N.init (fun _ => keepsBlock_empty)
    (fun i Y x hx hY => inv_update F i Y x hx hY) ψ env henv

/-- The connected routes of router `i` are in its main RIB. -/
def BaseIn (i : Fin N.size) (st : RouterState) : Prop :=
  ∀ c ∈ N.routers[i].base, c.nonRouting = false → c.admin = 0 → c.metric = 0 → c ∈ st.main

/-- Every next hop covered by a connected route resolves. -/
def Conn (i : Fin N.size) (st : RouterState) : Prop :=
  ∀ nh, connB N.routers[i] nh = true → Bgp.resolvable (Rib.ofRoutes st.main) nh = true

theorem upd_base (F : Facts N) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Open N i x) :
    BaseIn i (N.system.update i Y x) ∧ Conn i (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y x (nh_of_open hx)
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hb : BaseIn i st := by
    intro c hc h1 h2 h3
    rw [hmain]
    exact mem_mainRib_min (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc))))) h1 h2 h3
  refine ⟨hb, fun nh hnh => ?_⟩
  simp only [connB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hnh
  obtain ⟨c, hc, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnh
  have hcm := hb c hc h1 h3 h4
  rw [hmain] at hcm ⊢
  exact resolvable_mainRib hcm h2 c.network.len.isLt h5

/-- The router selects a BGP route for the destination. -/
def Good (st : RouterState) : Prop :=
  ∃ r ∈ st.bgpBest, r.network = FatTree.dst ∧ bgpProtoB r = true

theorem plain_of (F : Facts N) (i : Fin N.size) :
    N.routers[i].announcements = #[] ∧ ∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] := by
  have h := F.plain _ (Array.getElem_mem (xs := N.routers) i.isLt)
  simp only [plainB, Bool.and_eq_true, Array.isEmpty_iff] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i p hp
    exact ⟨p, hp, by simpa using h2⟩
  · cases h2

theorem upd_good (F : Facts N) (i : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[i].bgpLinks)
    (hprop : propB N N.routers[i] l = true) (hlt : l.sender < N.size)
    (Y : N.system.States) (x : Input) (hx : Open N i x)
    (hY : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k)) (hconn : Conn i (Y i))
    (hgood : Good (Y ⟨l.sender, hlt⟩)) : Good (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y x (nh_of_open hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨hann, p, hp, hagg⟩ := plain_of F i
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := by
    rw [← hsel]
  obtain ⟨rr, hrr, hrn, hrp⟩ := hgood
  have hrrU : rr ∈ U l.sender :=
    (Every.ofKeeps (hY ⟨l.sender, hlt⟩)).2.2.1 rr hrr (by simp [InBlock, blk, hrn])
  unfold propB at hprop
  split at hprop
  · cases hprop
  · rename_i k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hprop
    obtain ⟨⟨⟨hadv, hap⟩, hkb⟩, hall⟩ := hprop
    have h1 := hall rr hrrU
    simp only [blk, hrn, beq_self_eq_true, Bool.not_true, hrp, Bool.false_or] at h1
    split at h1
    · rename_i e hexp
      split at h1
      · rename_i z hz
        obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp hkb
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
        have hstk : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_eq hlt
        have he : e ∈ xs := exports_mem_adv hxs hkp hap hadv (by rw [hstk]; exact hrr) hexp
        have hsti : N.states Y N.routers[i].index = Y i := by
          rw [states_eq (by rw [idx_eq F i]; exact i.isLt)]
          congr 1; exact Fin.ext (idx_eq F i)
        have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
          unfold resolvedIn
          split at h1
          · rename_i nh hnh
            rw [hnh]; simp only [Bool.or_eq_true]
            right; rw [hsti]; exact hconn nh h1
          · split
            · simp_all
            · rfl
        obtain ⟨y, hy, hky⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e he z hz hres
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
          (old := (N.states Y N.routers[i].index).bgp) hy
        refine ⟨b, by rw [hbest]; exact hb, ?_, cand_proto hc hann hagg (mem_selectBgp (Or.inr hb))⟩
        have hyz : y.network = z.network := congrArg (·.1) hky
        rw [hbn, hyz, (importRoute_network hz).1, (exportRoute_network hexp).1, hrn]
      · cases h1
    · cases h1

theorem states_self (F : Facts N) (i : Fin N.size) (Y : N.system.States) :
    N.states Y N.routers[i].index = Y i := by
  rw [states_eq (by rw [idx_eq F i]; exact i.isLt)]
  congr 1; exact Fin.ext (idx_eq F i)

theorem upd_origin (F : Facts N) (i : Fin N.size) (hi : i.val = origin)
    (Y : N.system.States) (x : Input) (hx : Open N i x) (hbase : BaseIn i (Y i)) :
    Good (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y x (nh_of_open hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨hann, p, hp, hagg⟩ := plain_of F i
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := by
    rw [← hsel]
  have ho := F.origin
  unfold originB at ho
  have hget : N.routers[origin]? = some N.routers[i] := by
    rw [← hi]; exact Array.getElem?_eq_getElem i.isLt
  rw [hget] at ho
  simp only [hp, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.any_eq_true] at ho
  obtain ⟨c, hc', ⟨⟨⟨⟨_, hnr⟩, ha⟩, hm⟩, ⟨⟨name, mech⟩, hnm, hpolm⟩⟩⟩ := ho
  simp only at hpolm
  split at hpolm
  · rename_i pol hpol
    split at hpolm
    · rename_i y hy
      have hcm : c ∈ (N.states Y N.routers[i].index).main := by
        rw [states_self F]; exact hbase c hc' hnr ha hm
      obtain ⟨z, hz, hzn⟩ := origin_cand hc hnm hpol hcm hy
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (old := (N.states Y N.routers[i].index).bgp) hz
      refine ⟨b, by rw [hbest]; exact hb, ?_, cand_proto hc hann hagg (mem_selectBgp (Or.inr hb))⟩
      rw [hbn, hzn, dst_of_blk hpolm]
    · cases hpolm
  · cases hpolm

end FatTree.Open.K20.Trial
