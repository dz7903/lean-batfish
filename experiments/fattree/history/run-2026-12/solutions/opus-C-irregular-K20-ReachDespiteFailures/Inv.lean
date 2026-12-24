import experiments.fattree.runs.trial.Basic

/-!
# The invariant: every router keeps the destination within its interface

`blockRouter`: the conditions of `step_blockP` for every router, from the structural checks
(`Basic`) and the verification conditions of the links (`keep_vc`) and of `edge0_0`'s
redistribution (`orig_vc`), proved by the solver.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] network snapshot

/-- The interface of router `k`. -/
def Pof (k : Nat) : Route → Prop := P (role k)

/-- No peer outside the network. -/
def Menu : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem PIn_P : ∀ {q : Role} {z : Route}, PIn q z → P q z
  | .origin, _, h => h.elim
  | .edge, _, h => h
  | .aggr0, _, h => h
  | .aggr, _, h => h
  | .core, _, h => h

theorem isBgp_of_P {q : Role} (hq : q ≠ .origin) {x : Route} (h : P q x) : x.isBgpRoute = true := by
  cases q
  · exact absurd rfl hq
  · simp [Route.isBgpRoute, h.1, h.2]
  all_goals simp [Route.isBgpRoute, h.1, h.2.1]

theorem P_origin_of_base {y : Route} (hb : y.bgp = none) (hg : y.generated = false) :
    P .origin y := by
  refine ⟨hg, ?_, ?_, ?_, ?_⟩ <;> simp [Route.asPath, Route.communities, hb, LeanBatfish.CommunitySet.contains_empty, LeanBatfish.Smt.AsPath.render_nil]

theorem inBlock_dst {x : Route} (h : InBlock block x) : x.network = FatTree.dst := by
  simpa [InBlock, block] using h

theorem eq_oF {i : Fin network.size} (h : role i = .origin) : i = oF :=
  Fin.ext (origin_parts.2.1 i i.isLt h)

theorem getElem?_router {j : Nat} {k : Router} (h : network.routers[j]? = some k) :
    ∃ hj : j < network.size, network.routers[j] = k := by
  obtain ⟨hj, hk⟩ := Array.getElem?_eq_some_iff.mp h
  exact ⟨hj, hk⟩

/-- What a neighbor sends of its interface, imported, is within what the router may receive. -/
theorem send_in (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i.val].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route}
    (hx : P (role l.sender) x) (hin : InBlock block x) :
    SendFitsP block (PIn (role i)) k l.session.reverse network.routers[i.val].config l.session x := by
  obtain ⟨hlt, -, -, -, -, -⟩ := link_parts (i := i) hl
  obtain ⟨hj, rfl⟩ := getElem?_router hk
  have hcu : network.routers[l.sender].config = configAt snapshot l.sender :=
    config_eq ⟨l.sender, hlt⟩
  have hcv : network.routers[i.val].config = configAt snapshot i := config_eq i
  have hmem := mem_allLinks (i := i) hl
  rw [hcv]
  refine sendFitsP_of_main hcu ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact keep_vc _ hmem.1 x (fun p hp => by cases hp; exact inBlock_dst hin)
        ⟨hx, fun _ => by simp [hb]⟩
  · intro hnb
    by_cases hro : role l.sender = .origin
    · rw [hro] at hx
      exact ⟨hx.1, keep_vc _ (hmem.2 hro) x (fun p hp => by cases hp; exact inBlock_dst hin)
        ⟨hro ▸ hx, fun h => by cases h⟩⟩
    · rw [isBgp_of_P hro hx] at hnb; cases hnb

/-- The conditions of `step_blockP` on router `i`. -/
theorem blockRouter (i : Fin network.size) :
    BlockRouterP network block Pof Menu network.routers[i] := by
  obtain ⟨hidx, -, -, hospf, hisis, hext, hann, hstat, hgen, hol, hil1, hil2, hbase, ⟨p0, hp0, hagg, -⟩,
    -, -, -, -⟩ := routerOk_parts i
  have hcfg := config_eq i
  simp only [Fin.getElem_fin] at *
  refine ⟨?_, hstat, hgen, hol, hil1, hil2, ?_, ?_, ?_⟩
  · intro y hy hin
    rcases hbase y hy with h | ⟨ho, hb, hg⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [Pof, hidx, ho, origin_parts.1]
      exact P_origin_of_base hb hg
  · simp [OspfOwnP, hospf]
  · simp [IsisOwnP, hisis]
  · refine ⟨by simp [hann], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hp0] at hp; cases hp; exact hagg
    · intro p hp name mech hm pol hpol x hx hin y hy
      rw [Pof, hidx] at hx ⊢
      by_cases hro : role i = .origin
      · have hi := eq_oF hro
        subst hi
        obtain ⟨-, -, hexp, ⟨p', hp', hred, hind⟩, hfind, -⟩ := origin_parts
        simp only [Fin.getElem_fin] at hexp hp'
        rw [hp'] at hp; cases hp
        simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
          List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hred, hcfg] at hpol
          simp only [Option.bind_some] at hpol
          rw [show oF.val = o from rfl, hfind] at hpol
          cases hpol
          rw [hcfg] at hy
          rw [hro]
          exact fun _ => (of_triple (orig_vc p _ x (hro ▸ hx) (inBlock_dst hin)) hy y rfl).1
        · rw [hind] at hpol; cases hpol
      · rw [redistribute_bgpRoute (isBgp_of_P hro hx)] at hy
        cases hy
    · intro ip s hs
      rw [hext] at hs; simp at hs
    · intro l hl k hk
      obtain ⟨_, _, _, hadd, _, _⟩ := link_parts hl
      exact hadd
    · intro l hl k hk
      obtain ⟨_, _, _, _, hg, _⟩ := link_parts hl
      exact hg
    · intro l hl k hk x hx hin
      rw [Pof, hidx]
      exact (send_in i hl hk hx hin).mono fun z hz => PIn_P hz

end FatTree.Irregular.K20.Sol
