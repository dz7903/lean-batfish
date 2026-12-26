import experiments.fattree.runs.trial.Live

/-!
# The CB-roots and CB-edges
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Policy LeanBatfish.Reasoning FatTree.Abs FatTree.Comm

theorem resolvable_of_covered {v : Fin network.size} {Y : network.system.States} {x : Input}
    {st : RouterState}
    (hstep : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hfwd : AllFwd st) {ip : Ip} (hcov : covered network.routers[v] ip = true) :
    Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hstep
  unfold covered at hcov
  obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp hcov
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
  obtain ⟨hnr, hnet⟩ := hbc
  have hfwd' := (AllFwd.tables hfwd).1
  rw [hmain] at hfwd' ⊢
  refine (mainRib_nonempty ⟨b, ?_, rfl, hnr⟩).elim fun y ⟨hy, hyn⟩ =>
    resolvable_mainRib hy (hfwd' y hy) b.network.len.isLt (by rw [hyn]; exact hnet)
  exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hb))))

theorem policies_ok (v : Fin network.size) :
    PoliciesOkK network.routers[v].config (defaultNamesK network.routers[v].config) :=
  (routerOk_ofK (N := network) (Array.all_eq_true'.mp step_checkK _ (Array.getElem_mem _))).policies

section
variable {p : Prefix} {S : List Nat}

theorem conn_update {v : Fin network.size} {Y : network.system.States} {x : Input}
    (hadm : Announced network p S [] v x) (hY : ∀ w, Inv p S w (Y w)) :
    Q p v .conn (network.system.update v Y x) := by
  obtain ⟨st, hstep, hup⟩ := update_okK network step_checkK v Y x (announced_nh hadm)
  rw [hup]
  have F := rf v
  have hfwd := step_fwd hstep F.fwd (states_fwd hY) (announced_fwd hadm)
  refine ⟨fun l hl => resolvable_of_covered hstep hfwd ?_, fun e he =>
    resolvable_of_covered hstep hfwd (F.ext e he).2.2⟩
  have h := F.links l hl
  simp only [linkStruct, Bool.and_eq_true] at h
  exact h.2

/-- An AS path whose ASes are all below `b` does not contain an AS at or above `b`. -/
theorem not_containsAs {path : AsPath} {asn b : Nat} (hp : ∀ s ∈ path, ∀ a ∈ s.asns, a < b)
    (hb : b ≤ asn) : Bgp.AsPath.containsAs path asn = false := by
  unfold Bgp.AsPath.containsAs
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s, hs, hc⟩ := Array.any_eq_true'.mp h
  simp only [Bgp.AsSet.contains, Array.contains_iff_mem] at hc
  exact absurd (hp s hs asn hc) (Nat.not_lt.mpr hb)

theorem has_root (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) {v : Fin network.size}
    (hv : tierOf v = some 2) {Y : network.system.States} {x : Input}
    (hadm : Announced network p S [] v x) (hY : ∀ w, Inv p S w (Y w))
    (hown : Q p v .conn (Y v)) : Q p v .has (network.system.update v Y x) := by
  obtain ⟨a, ha, hap, e, he, hea⟩ := hadm.2.2 hv (List.not_mem_nil)
  obtain ⟨st, hstep, hup⟩ := update_okK network step_checkK v Y x (announced_nh hadm)
  rw [hup]
  have F := rf v
  have hold : network.states Y network.routers[v].index = Y v := by
    rw [F.index]; exact states_val Y v
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hstep
  obtain ⟨bp, hbp, _⟩ := F.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  -- the WAN announcement and the peer it comes from
  have hio := hadm.2.1 a ha hap
  obtain ⟨net, path, comms, med, origin, ha2⟩ := hadm.1 a ha
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
    ((Array.find?_isSome (p := fun (e : Ip × Bgp.Session) => e.1 == a.1)).mpr ⟨e, he, by simp [hea]⟩)
  have he'mem := Array.mem_of_find?_eq_some he'
  have he'ip : e'.1 = a.1 := by simpa using Array.find?_some (p := fun (e : Ip × Bgp.Session) => e.1 == a.1) he'
  -- the import policy takes it
  have W := F.wan
  unfold wanSafe at W
  have We := Array.all_eq_true'.mp W e' he'mem
  split at We
  · simp at We
  rename_i pi hpi
  have hwb : wanBits (bitsOf a.2.communities) = true := by
    obtain ⟨_, hd, hx, hne', hna, _⟩ := hio
    simp only [wanBits, Bool.and_eq_true, Bool.not_eq_true']
    rw [contains_bitsOf (by decide), contains_bitsOf (by decide), contains_bitsOf (by decide),
      contains_bitsOf (by decide)]
    exact ⟨⟨⟨hx, hd⟩, hne'⟩, hna⟩
  have Wp := List.all_eq_true.mp We (bitsOf a.2.communities) (bitsOf_mem _)
  simp only [hwb, Bool.not_true, Bool.false_or] at Wp
  have hfab : fabOf network.routers[v].config a.2.network = false := by
    rw [hap]; exact fabOf_false hp v
  have Wf := List.all_eq_true.mp Wp (fabOf network.routers[v].config a.2.network)
    (by cases fabOf network.routers[v].config a.2.network <;> simp)
  split at Wf
  · simp at Wf
  rename_i acc L habs
  have hten : tenantTags.any (bitsOf a.2.communities).contains = true := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
    obtain ⟨h1, h8⟩ := hS t ht
    apply List.any_eq_true.mpr
    refine ⟨tenantTag t, tenantTag_mem h1 h8, ?_⟩
    rw [contains_bitsOf (tenantTags_sub _ (tenantTag_mem h1 h8))]
    exact (hio.1 t h1 h8).mpr ht
  rw [hfab] at Wf
  simp only [hten, Bool.not_true, Bool.false_or, Bool.and_eq_true] at Wf
  have hacc : acc = true := Wf.2
  subst hacc
  obtain ⟨o, ho⟩ := importRoute_okK (policies_ok v) (s := e'.2) (r := a.2) (by rw [ha2]; rfl)
  have hasn := not_containsAs (asn := e'.2.localAs) hio.2.2.2.2.2 (F.ext e' he'mem).2.1
  obtain ⟨z, rfl, hzn, hznh⟩ := import_live (fabOf_named _ _)
    (fun z hz => (contains_bitsOf hz).symm) F.out (by rw [ha2]; rfl) hasn (ip := a.1)
    (by rw [ha2]; rfl) hpi habs ho
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e' he' z ho (by
    unfold resolvedIn; rw [hznh]; simp only; rw [hold]
    have := hown.2 e' he'mem; rw [he'ip] at this; simp [this])
  have hyn : y.network = p := by
    have := congrArg Prod.fst hyk; simp only [sourceKey] at this; rw [this, hzn, hap]
  have h2 := congrArg Prod.snd hsel
  simp only at h2
  show ∃ r ∈ st.bgpBest, r.network = p
  rw [h2]
  exact (selectBgp_nonempty hy).imp fun b ⟨hb, hbn⟩ => ⟨hb, hbn.trans hyn⟩

theorem containsAs_cons {a asn : Nat} {path : AsPath} (hne : a ≠ asn)
    (hp : Bgp.AsPath.containsAs path asn = false) :
    Bgp.AsPath.containsAs (#[AsSet.single a] ++ path) asn = false := by
  unfold Bgp.AsPath.containsAs at *
  rw [Array.any_append]
  simp only [Bool.or_eq_false_iff]
  refine ⟨?_, hp⟩
  simp [Bgp.AsSet.contains, AsSet.single, Ne.symm hne]

theorem getElem?_fin (w : Fin network.size) : network.routers[w.val]? = some network.routers[w] :=
  Array.getElem?_eq_getElem w.isLt

theorem hold_eq (v : Fin network.size) (Y : network.system.States) :
    network.states Y network.routers[v].index = Y v := by
  rw [(rf v).index]; exact states_val Y v

theorem not_containsAs' {path : AsPath} {asn : Nat}
    (hp : ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000 ∨ 4200100000 ≤ a)
    (h1 : 4200000000 ≤ asn) (h2 : asn < 4200100000) : Bgp.AsPath.containsAs path asn = false := by
  unfold Bgp.AsPath.containsAs
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s, hs, hc⟩ := Array.any_eq_true'.mp h
  simp only [Bgp.AsSet.contains, Array.contains_iff_mem] at hc
  rcases hp s hs asn hc with h3 | h3
  · exact absurd h3 (Nat.not_lt.mpr h1)
  · exact absurd h2 (Nat.not_lt.mpr h3)

theorem has_edge {src dst : Fin network.size} (hlive : linkLive src dst = true)
    (htier : tierOf src = some 2 ∨ (tierOf src = some 1 ∧ tierOf dst = some 0))
    {Y : network.system.States} {x : Input}
    (hadm : Announced network p S [] dst x) (hY : ∀ w, Inv p S w (Y w))
    (hsrc : Q p src .has (Y src)) (hown : Q p dst .conn (Y dst)) :
    Q p dst .has (network.system.update dst Y x) := by
  obtain ⟨r0, hr0, hr0p⟩ := hsrc
  have g0 : Good S src r0 := (hY src).2 r0 (Or.inr (Or.inl hr0)) hr0p
  unfold linkLive at hlive
  obtain ⟨l, hl, hll⟩ := Array.any_eq_true'.mp hlive
  simp only [Bool.and_eq_true, beq_iff_eq] at hll
  obtain ⟨hsend, hall⟩ := hll
  have hk := getElem?_fin src
  rw [← hsend] at hk
  have hks : network.states Y l.sender = Y src := by rw [hsend]; exact states_val Y src
  have hallP := List.all_eq_true.mp hall (bitsOf r0.communities) (bitsOf_mem _)
  have gb := g0.bits
  simp only [gb, Bool.not_true, Bool.false_or] at hallP
  split at hallP
  · rename_i acc Q ht
    subst hallP
    unfold transfer at ht
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨pe, hpe, pi, ⟨nm, hnm, hfind⟩, ⟨acc1, L1⟩, h1, ⟨acc2, L2⟩, h2, heq⟩ := ht
    simp only [Prod.mk.injEq, Bool.and_eq_true] at heq
    obtain ⟨⟨hacc1, hacc2⟩, _⟩ := heq
    subst hacc1; subst hacc2
    have LS := (rf dst).links l hl
    simp only [linkStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at LS
    simp only [hk, Option.map_some, Option.getD_some] at LS
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hebgp⟩, hadd⟩, hai⟩, hgen⟩, hsc⟩, hmode⟩, hne⟩, hlocal⟩, _⟩, haggr⟩, _⟩,
      hcov⟩ := LS
    have hebgp' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using hebgp
    obtain ⟨st, hstep, hup⟩ := update_okK network step_checkK dst Y x (announced_nh hadm)
    rw [hup]
    have F := rf dst
    have hold := hold_eq dst Y
    obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hstep
    obtain ⟨bp, hbp, _⟩ := F.bgp
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
    have hxs' := hxs
    rw [hks] at hxs'
    obtain ⟨o, ho⟩ := exportRoute_okK (policies_ok src) (by rw [hpe]; rfl) r0
    have gbits : ∀ c ∈ T, r0.communities.contains c = (bitsOf r0.communities).contains c :=
      fun c hc => (contains_bitsOf hc).symm
    have hgb := gb
    simp only [goodBits, Bool.and_eq_true, Bool.not_eq_true'] at hgb
    have hne' : r0.communities.contains Bgp.noExport = false := by
      rw [gbits _ (by decide)]; exact hgb.1.1.2
    have hna' : r0.communities.contains Bgp.noAdvertise = false := by
      rw [gbits _ (by decide)]; exact hgb.1.2
    obtain ⟨x0, rfl⟩ := export_live gbits (rf src).out g0.bgp hebgp' hmode hne' hna' hpe h1 ho
    have E := export_facts gbits (rf src).out hsc hebgp' ho hpe h1
    obtain ⟨sbp, hsbp, _⟩ := (rf src).bgp
    have hx0 : x0 ∈ xs := exports_mem' hxs' hsbp hadd hai hr0 ho
    obtain ⟨o', ho'⟩ := importRoute_okK (policies_ok dst) (s := l.session) (r := x0)
      (by simp [Route.nextHopIp?, E.2.2.2.2.1])
    have hasn : Bgp.AsPath.containsAs x0.asPath l.session.localAs = false := by
      rw [E.2.2.1, show l.session.reverse.localAs = l.session.remoteAs from rfl]
      refine containsAs_cons hne ?_
      rcases htier with h | ⟨h, h'⟩
      · exact not_containsAs (g0.wan h) hlocal
      · refine not_containsAs' (g0.aggr h) hlocal ?_
        rcases haggr with (h3 | h3) | h3
        · exact absurd h h3
        · exact absurd h' h3
        · exact h3
    obtain ⟨z, rfl, hzn, hznh⟩ := import_live (named := []) (by simp) E.2.1 F.out E.2.2.2.2.2.2
      hasn (ip := l.session.remoteIp) (by simp [Route.nextHopIp?, E.2.2.2.2.1]; rfl) (by rw [hnm]; exact hfind) h2 ho'
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs x0 hx0 z ho' (by
      unfold resolvedIn; rw [hznh]; simp only; rw [hold]
      have := hown.1 l hl; simp [this])
    have hyn : y.network = p := by
      have := congrArg Prod.fst hyk; simp only [sourceKey] at this
      rw [this, hzn, E.2.2.2.1, hr0p]
    have h2' := congrArg Prod.snd hsel
    simp only at h2'
    show ∃ r ∈ st.bgpBest, r.network = p
    rw [h2']
    exact (selectBgp_nonempty hy).imp fun b ⟨hb, hbn⟩ => ⟨hb, hbn.trans hyn⟩
  · simp at hallP

theorem root_update (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) :
    ∀ r ∈ cbRoots, ∀ Y x, Announced network p S [] r.router x → (∀ w, Inv p S w (Y w)) →
      (∀ j ∈ r.own, Q p r.router j (Y r.router)) →
      Q p r.router r.concl (network.system.update r.router Y x) := by
  intro r hr
  simp only [cbRoots, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and] at hr
  rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
  · intro Y x hadm hY _
    exact conn_update hadm hY
  · intro Y x hadm hY hown
    exact has_root hp hS hne (by simpa using hv) hadm hY (hown .conn (by simp))

theorem edge_update (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) :
    ∀ e ∈ cbEdges, ∀ Y x, Announced network p S [] e.dst x → (∀ w, Inv p S w (Y w)) →
      Q p e.src e.prem (Y e.src) → (∀ j ∈ e.own, Q p e.dst j (Y e.dst)) →
      Q p e.dst e.concl (network.system.update e.dst Y x) := by
  intro e he Y x hadm hY hsrc hown
  have hl := List.all_eq_true.mp edges_live e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
  simp only [cbEdges, List.mem_map] at he
  obtain ⟨⟨a, b⟩, _, rfl⟩ := he
  exact has_edge hl.1 hl.2 hadm hY hsrc (hown .conn (by simp))

end

end FatTree.Exits.K4
