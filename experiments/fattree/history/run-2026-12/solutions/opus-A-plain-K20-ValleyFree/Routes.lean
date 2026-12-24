import experiments.fattree.runs.trial.Walk
import experiments.fattree.runs.trial.Policy

/-! How routes for the destination move: export, import, origination. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning
attribute [local irreducible] FatTree.Plain.K20.network
set_option linter.unusedSimpArgs false

theorem exportShape_of {c : Configuration} {pol : RoutingPolicy} (h : isExportShape c pol = true) :
    ∃ cname common, pol.statements = #[.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]] ∧
      c.routingPolicies.find? cname = some common ∧ common.statements = #[.static .returnTrue] := by
  unfold isExportShape at h
  split at h <;> try cases h
  next cname ts fs heq =>
  split at h <;> try cases h
  next hts hfs =>
  split at h <;> try cases h
  next common hc =>
  split at h <;> try cases h
  next hcs =>
  refine ⟨cname, common, ?_, hc, ?_⟩
  · apply Array.toList_inj.mp; rw [heq]; simp [← Array.toList_inj, hts, hfs]
  · apply Array.toList_inj.mp; rw [hcs]

theorem export_eq {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy} (x : Route)
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hsh : isExportShape c pol = true) :
    Bgp.exportRoute c s x = .ok ((Bgp.preExport s x).map fun pre => Bgp.postExport s x.nextHopIp? pre) := by
  obtain ⟨cname, common, hp, hc, hcs⟩ := exportShape_of hsh
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s x with
  | none => simp [hpre, pure, Except.pure]
  | some pre =>
    have := exportPol_process (Bgp.policyContext c s .out x) pre cname common pol hc hcs hp
    simp [hpre, hpol, this, bind, Except.bind, pure, Except.pure]

/-- What a router learns from a neighbor's export of `x`. -/
structure LearnedFrom (i : Nat) (l : BgpLink) (x z : Route) : Prop where
  bgp : ∃ b, z.bgp = some b ∧ b.weight = 0 ∧ b.localPreference = BgpAttrs.defaultLocalPreference ∧
    b.originMechanism = .learned ∧ b.receivedFrom = .ip l.session.remoteIp ∧
    b.asPath = #[AsSet.single (asnOf l.sender)] ++ x.asPath ∧
    Bgp.AsPath.containsAs b.asPath (asnOf i) = false ∧ b.communities = {} ∧ b.pathId = none
  network : z.network = x.network
  protocol : z.protocol = .bgp
  nextHop : z.nextHop = .ip l.session.remoteIp

theorem learned_of {i : Nat} (hi : i < 500) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) {x y z : Route}
    (hy : Bgp.exportRoute (rt l.sender).config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute (rt i).config l.session y = .ok (some z)) : LearnedFrom i l x z := by
  have lf := linkFacts hi hl
  obtain ⟨pol, hpol, hsh⟩ := lf.exp
  rw [export_eq (s := l.session.reverse) x hpol hsh] at hy
  cases hpre : Bgp.preExport l.session.reverse x with
  | none => rw [hpre] at hy; cases hy
  | some pre =>
    rw [hpre] at hy
    simp only [Option.map_some, Except.ok.injEq, Option.some.injEq] at hy
    subst hy
    have hpa : pre.asPath = x.asPath ∧ pre.nextHop = .discard ∧ pre.network = x.network := by
      unfold Bgp.preExport at hpre
      cases hb : x.bgp with
      | none => simp [hb, bind, Option.bind] at hpre
      | some a =>
        simp only [hb, bind, Option.bind, guard, failure, pure] at hpre
        repeat' split at hpre
        all_goals (try simp at hpre)
        all_goals (subst hpre; simp [Route.asPath, hb])
    unfold Bgp.importRoute at hz
    have heb : l.session.reverse.isEbgp = true := lf.ebgp
    obtain ⟨hpa1, hpa2, hpa3⟩ := hpa
    simp only [Bgp.postExport, heb, lf.ebgp, lf.imp, ite_true, Route.nextHopIp?, hpa2, Option.bind_none] at hz
    have hgp : ∀ r : Route, (r.bgp.getD {}).asPath = r.asPath := by
      intro r; unfold Route.asPath; cases r.bgp <;> rfl
    have hdrop : Bgp.dropNonTransitive {} = {} := rfl
    have hsc := lf.sc; have hsec := lf.sec
    simp only [Bgp.Session.reverse] at hz hsc hsec ⊢
    simp only [hgp, hpa1, hsc, hsec, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
      hdrop, lf.remoteAs, lf.localAs, Bool.not_true, Bool.false_and] at hz
    split at hz
    · simp [pure, Except.pure] at hz
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hz
      subst hz
      refine ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using hc, rfl, rfl⟩, hpa3, rfl, rfl⟩

theorem learned_exists {i : Nat} (hi : i < 500) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) {x : Route}
    {a : BgpAttrs} (hb : x.bgp = some a) (hc : a.communities = {})
    (hnc : Bgp.AsPath.containsAs (#[AsSet.single (asnOf l.sender)] ++ x.asPath) (asnOf i) = false) :
    ∃ y z, Bgp.exportRoute (rt l.sender).config l.session.reverse x = .ok (some y) ∧
      Bgp.importRoute (rt i).config l.session y = .ok (some z) := by
  have lf := linkFacts hi hl
  obtain ⟨pol, hpol, hsh⟩ := lf.exp
  rw [export_eq (s := l.session.reverse) x hpol hsh]
  have hpre : ∃ pre, Bgp.preExport l.session.reverse x = some pre ∧ pre.asPath = x.asPath ∧
      pre.nextHop = .discard := by
    have haro := lf.aro
    have heb := lf.ebgp
    unfold Bgp.preExport
    simp only [Bgp.Session.reverse] at haro heb ⊢
    simp [hb, bind, Option.bind, guard, failure, pure, hc, CommunitySet.contains, heb, haro,
      Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList, Route.asPath]
  obtain ⟨pre, hpre, hpa, hnh⟩ := hpre
  refine ⟨_, ?z, by rw [hpre]; rfl, ?h⟩
  case h =>
    have hgp : (pre.bgp.getD {}).asPath = pre.asPath := by
      unfold Route.asPath; cases pre.bgp <;> rfl
    unfold Bgp.importRoute
    have heb : l.session.reverse.isEbgp = true := lf.ebgp
    simp only [Bgp.postExport, heb, lf.imp, ite_true, Route.nextHopIp?, hnh, hgp, hpa]
    simp only [Bgp.Session.reverse, lf.remoteAs, lf.localAs, hnc]
    rfl

theorem ifShape_of {st : Statement} {a : PrefixSpace × Array RoutingProtocol} (h : ifShape st = some a) :
    ∃ og, st = .ifThen (.conjunction #[.matchPrefixSet (.explicit a.1), .not (.matchProtocol a.2)])
      #[.setOrigin og, .static .exitAccept] #[] := by
  unfold ifShape at h
  split at h <;> try cases h
  next cs ts fs =>
  split at h <;> try cases h
  next space ps og hcs hts hfs =>
  refine ⟨og, ?_⟩
  have e1 : cs = #[.matchPrefixSet (.explicit space), .not (.matchProtocol ps)] := Array.toList_inj.mp (by simp [hcs])
  have e2 : ts = #[.setOrigin og, .static .exitAccept] := Array.toList_inj.mp (by simp [hts])
  have e3 : fs = #[] := Array.toList_inj.mp (by simp [hfs])
  subst e1 e2 e3; rfl

theorem redistShape_of {pol : RoutingPolicy} {l : List (PrefixSpace × Array RoutingProtocol)}
    (h : redistShape pol = some l) :
    (∃ w a og, l = [a] ∧ pol.statements = #[.setWeight w,
      .ifThen (.conjunction #[.matchPrefixSet (.explicit a.1), .not (.matchProtocol a.2)]) #[.setOrigin og, .static .exitAccept] #[],
      .static .exitReject]) ∨
    (∃ w a b og1 og2, l = [a, b] ∧ pol.statements = #[.setWeight w,
      .ifThen (.conjunction #[.matchPrefixSet (.explicit a.1), .not (.matchProtocol a.2)]) #[.setOrigin og1, .static .exitAccept] #[],
      .ifThen (.conjunction #[.matchPrefixSet (.explicit b.1), .not (.matchProtocol b.2)]) #[.setOrigin og2, .static .exitAccept] #[],
      .static .exitReject]) := by
  unfold redistShape at h
  split at h
  next w s1 hst =>
    cases h1 : ifShape s1 with
    | none => rw [h1] at h; cases h
    | some a =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨og, rfl⟩ := ifShape_of h1
      exact Or.inl ⟨w, a, og, rfl, Array.toList_inj.mp (by simp [hst])⟩
  next w s1 s2 hst =>
    cases h1 : ifShape s1 with
    | none => rw [h1] at h; cases h
    | some a =>
    cases h2 : ifShape s2 with
    | none => rw [h1, h2] at h; cases h
    | some b =>
      rw [h1, h2] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨og1, rfl⟩ := ifShape_of h1
      obtain ⟨og2, rfl⟩ := ifShape_of h2
      exact Or.inr ⟨w, a, b, og1, og2, rfl, Array.toList_inj.mp (by simp [hst])⟩
  next => cases h

def _root_.LeanBatfish.Route.asNonRouting (r : Route) : Route := { r with nonRouting := true }

theorem redist_eq {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy} {mech : OriginMechanism}
    {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    x.isBgpRoute = false ∧ ∃ ctx o, ctx.original = x ∧ Policy.process ctx pol
      (Bgp.fromMainRib x p.routerId x.nextHopIp? p.ebgpAdminCost .bgp mech).asNonRouting = .ok o ∧
      o.accepted = true ∧ y = o.output := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · rename_i hb
    obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; exact ⟨by simpa using hb, _, o, rfl, ho, ‹_›, rfl⟩
    · cases h

/-- A route for the destination that a router originates: only `e0` does, with an empty AS
path. -/
theorem orig_dst {i : Nat} (hi : i < 500) {p : BgpProcess} (hp : (rt i).bgp = some p) {name : String}
    (hn : p.redistributionPolicy = some name) {pol : RoutingPolicy}
    (hf : (rt i).config.routingPolicies.find? name = some pol) {mech : OriginMechanism} {x y : Route}
    (h : Bgp.redistribute (rt i).config p pol mech x = .ok (some y)) (hyd : y.network = FatTree.dst) :
    i = e0 ∧ y.asPath = #[] ∧ y.bgp.isSome = true ∧ y.communities = {} := by
  obtain ⟨p', hp', _, _, name', pol', l, hn', hf', hs, hne, _⟩ := (routerFacts hi).bgp
  rw [hp] at hp'; cases hp'
  rw [hn] at hn'; cases hn'
  rw [hf] at hf'; cases hf'
  obtain ⟨_, ctx, o, hctx, ho, hacc, rfl⟩ := redist_eq h
  have hnet := process_network ho
  simp only [Bgp.fromMainRib, Route.asNonRouting] at hnet
  rw [hyd] at hnet
  have key : (∃ a ∈ l, a.1.containsPrefix FatTree.dst = true) ∧ o.output.asPath = #[] ∧
      o.output.communities = {} ∧ o.output.bgp.isSome = true := by
    rcases redistShape_of hs with ⟨w, a, og, rfl, hst⟩ | ⟨w, a, b, og1, og2, rfl, hst⟩
    · have := redist_process _ _ _ w a.1 a.2 og hst o ho
      refine ⟨⟨a, by simp, ?_⟩, ?_, ?_, ?_⟩
      · have := (this.1 hacc).1; simpa [hctx, ← hnet] using this
      · rw [this.2.2.1]; rfl
      · rw [this.2.2.2.1]; rfl
      · rw [this.2.2.2.2]; rfl
    · have := redist2_process _ _ _ w a.1 b.1 a.2 b.2 og1 og2 hst o ho
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases this.1 hacc with h1 | h1
        · exact ⟨a, by simp, by simpa [hctx, ← hnet] using h1⟩
        · exact ⟨b, by simp, by simpa [hctx, ← hnet] using h1⟩
      · rw [this.2.2.1]; rfl
      · rw [this.2.2.2.1]; rfl
      · rw [this.2.2.2.2]; rfl
  obtain ⟨⟨a, ha, hc⟩, h1, h2, h3⟩ := key
  refine ⟨?_, h1, h3, h2⟩
  by_cases hne2 : i = e0
  · exact hne2
  · rw [hne hne2 a ha] at hc; cases hc

theorem routers_get? {j : Nat} (hj : j < 500) : network.routers[j]? = some (rt j) := by
  have : j < network.routers.size := by rw [show network.routers.size = network.size from rfl, size_eq]; exact hj
  rw [Array.getElem?_eq_getElem this]
  unfold rt; rw [getElem!_pos network.routers j this]

/-- **Candidates for the destination**: `e0`'s own route, or an import of what a neighbor
sends. -/
theorem cand_dst {i : Nat} (hi : i < 500) {p : BgpProcess} (hp : (rt i).bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : (rt i).bgpCandidates network.routers p X old oldMain #[] = .ok cands) {y : Route}
    (hy : y ∈ cands) (hyd : y.network = FatTree.dst) :
    (i = e0 ∧ y.asPath = #[] ∧ y.bgp.isSome = true ∧ y.communities = {}) ∨
    (∃ l ∈ (rt i).bgpLinks, ∃ xs, (rt l.sender).exports (X l.sender) l.session.reverse = .ok xs ∧
      ∃ x ∈ xs, Bgp.importRoute (rt i).config l.session x = .ok (some y)) := by
  have rf := routerFacts hi
  obtain ⟨p', hp', hagg, hind, name, pol, l, hn, hf, _, _, _⟩ := rf.bgp
  rw [hp] at hp'; cases hp'
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨nm, mech⟩, hmem, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [rf.rib, ite_true, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hn, Option.bind_some, hf] at hzs
      obtain ⟨x, _, ws, hws, hy⟩ := mem_collect hzs hy
      exact orig_dst hi hp hn hf (mem_ret_toArray hws hy) hyd
    · simp only [hind, Option.bind_none, pure, Except.pure, Except.ok.injEq] at hzs
      subst hzs; simp at hy
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
      rw [rf.ann] at ha; simp at ha
    · right
      obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      have hk := routers_get? (linkFacts hi hl).sender
      simp only [hk] at hzs
      obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨l, hl, xs, hxs, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
    · obtain ⟨a, ha, _⟩ := mem_collect hextl hy
      simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

/-- What a router sends: exports of its best paths (no add-path, no routes generated for the
neighbor, BGP exported from the BGP RIB). -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false)
    (hrib : k.config.exportBgpFromBgpRib = true) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      try simp only [] at hpairs
      split at hpairs
      case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
      case h_1 p' _ =>
        obtain ⟨fromRib, hrib', hpairs⟩ := bind_ok hpairs
        simp only [hrib, ite_true, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
        subst hpairs
        simp only [Array.append_empty] at hq
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib' hq
        split at hws
        · obtain ⟨o, ho, hws⟩ := bind_ok hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r'' =>
            have hq' : r = x ∧ r' = r'' := by simpa using hq
            have ho' : Bgp.exportRoute k.config s x = .ok (some y) := by rw [hyr, hq'.2]; exact ho
            have hx := Array.mem_toList_iff.mp hx
            rw [hadd] at hx
            exact ⟨x, hx, ho'⟩
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · obtain ⟨g, hg, _⟩ := mem_collect hgens hy
      rw [hgen] at hg; simp at hg

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hinact : s.advertiseInactive = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp [hinact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Plain.K20.Sol
