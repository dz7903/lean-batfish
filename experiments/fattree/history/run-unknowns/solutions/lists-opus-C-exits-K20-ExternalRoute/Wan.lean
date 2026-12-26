import experiments.fattree.runs.trial.Defs

/-!
# What the cores import from the WAN

Each core has one peer outside the network, the WAN. Its import policy, `FROM-WAN`, has one of
three residual programs (`wanTree0`, `wanTree1`, `wanTree2`; the cores differ in the attributes
they set), and the import's verification condition depends on the session only through
`ImportInfo`. So each condition is proved by the solver once per residual program, for any
`ImportInfo` (`wanKeep*`, `wanDeliver*`), and brought to each core by `import_sound`, once
computation has checked which residual program the core's import has.
-/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The session of router `i` with its peer outside the network, if it has one. -/
def wanSess (i : Nat) : Bgp.Session := (network.routers[i]!.externalPeers[0]!).2

/-- The residual of the import of router `i` from its peer outside the network. -/
def wanRes (i : Nat) : LinkRes :=
  resolveLink none (configAt snapshot i) (configAt snapshot i) (wanSess i)

/-- The residual programs of the cores' imports from the WAN, each once. -/
def wanTrees : List (Tree Bool) :=
  ((List.range network.size).filterMap fun i =>
    if tierOf i = 2 then (wanRes i).impPolicy else none).eraseDups

literal_def wanTree0 : Tree Bool := wanTrees[0]!
literal_def wanTree1 : Tree Bool := wanTrees[1]!
literal_def wanTree2 : Tree Bool := wanTrees[2]!

literal_def fabricList : RouteFilterList :=
  ((configAt snapshot 200).routeFilterLists.find? "FABRIC").get!

/-- An import whose residual program is `T`, on the values `imp` of its session. -/
def wanL (imp : ImportInfo) (T : Tree Bool) : LinkRes :=
  { pre := default, main := default, exp := .ret true, post := default, imp, impPolicy := some T }

/-- What the cores' imports keep: the route is external, has not gone down, and keeps its
tenants. -/
def WanPost (path : AsPath) (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (o : Option Route) : Prop :=
  ∀ z, o = some z → BaseI false z ∧ TenI 1 b1 z ∧ TenI 2 b2 z ∧ TenI 3 b3 z ∧
    TenI 4 b4 z ∧ TenI 5 b5 z ∧ TenI 6 b6 z ∧ TenI 7 b7 z ∧ TenI 8 b8 z ∧
    ∃ a, z.bgp = some a ∧ a.asPath = path

/-- What the cores' imports deliver: a route, with the peer as next hop. -/
def WanGets (ip : Ip) (o : Option Route) : Prop := ∃ z, o = some z ∧ z.nextHop = .ip ip

set_option maxHeartbeats 4000000

theorem wanKeep0 (imp : ImportInfo) (ip : Ip) (net : Prefix) (asPath : AsPath)
    (cs : CommunitySet) (med : Nat) (origin : OriginType) (b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h1 : cs.contains (tc 1) = b1) (h2 : cs.contains (tc 2) = b2)
    (h3 : cs.contains (tc 3) = b3) (h4 : cs.contains (tc 4) = b4)
    (h5 : cs.contains (tc 5) = b5) (h6 : cs.contains (tc 6) = b6)
    (h7 : cs.contains (tc 7) = b7) (h8 : cs.contains (tc 8) = b8)
    (hd : cs.contains downC = false) (he : cs.contains extC = false)
    (hx : cs.contains noExpC = false) (hy : cs.contains noAdvC = false) :
    (wanL imp wanTree0).vcImport (announcement ip net asPath cs med origin)
      (WanPost asPath b1 b2 b3 b4 b5 b6 b7 b8) (fun _ => True) := by
  simp only [tc, downC, extC, noExpC, noAdvC] at h1 h2 h3 h4 h5 h6 h7 h8 hd he hx hy
  unfold announcement
  generalize hQ : WanPost asPath b1 b2 b3 b4 b5 b6 b7 b8 = Q
  staged_unfold hQ [wanL, wanTree0, WanPost, BaseI, TenI, tc, downC, extC, noExpC, noAdvC]

theorem wanKeep1 (imp : ImportInfo) (ip : Ip) (net : Prefix) (asPath : AsPath)
    (cs : CommunitySet) (med : Nat) (origin : OriginType) (b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h1 : cs.contains (tc 1) = b1) (h2 : cs.contains (tc 2) = b2)
    (h3 : cs.contains (tc 3) = b3) (h4 : cs.contains (tc 4) = b4)
    (h5 : cs.contains (tc 5) = b5) (h6 : cs.contains (tc 6) = b6)
    (h7 : cs.contains (tc 7) = b7) (h8 : cs.contains (tc 8) = b8)
    (hd : cs.contains downC = false) (he : cs.contains extC = false)
    (hx : cs.contains noExpC = false) (hy : cs.contains noAdvC = false) :
    (wanL imp wanTree1).vcImport (announcement ip net asPath cs med origin)
      (WanPost asPath b1 b2 b3 b4 b5 b6 b7 b8) (fun _ => True) := by
  simp only [tc, downC, extC, noExpC, noAdvC] at h1 h2 h3 h4 h5 h6 h7 h8 hd he hx hy
  unfold announcement
  generalize hQ : WanPost asPath b1 b2 b3 b4 b5 b6 b7 b8 = Q
  staged_unfold hQ [wanL, wanTree1, WanPost, BaseI, TenI, tc, downC, extC, noExpC, noAdvC]

theorem wanKeep2 (imp : ImportInfo) (ip : Ip) (net : Prefix) (asPath : AsPath)
    (cs : CommunitySet) (med : Nat) (origin : OriginType) (b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h1 : cs.contains (tc 1) = b1) (h2 : cs.contains (tc 2) = b2)
    (h3 : cs.contains (tc 3) = b3) (h4 : cs.contains (tc 4) = b4)
    (h5 : cs.contains (tc 5) = b5) (h6 : cs.contains (tc 6) = b6)
    (h7 : cs.contains (tc 7) = b7) (h8 : cs.contains (tc 8) = b8)
    (hd : cs.contains downC = false) (he : cs.contains extC = false)
    (hx : cs.contains noExpC = false) (hy : cs.contains noAdvC = false) :
    (wanL imp wanTree2).vcImport (announcement ip net asPath cs med origin)
      (WanPost asPath b1 b2 b3 b4 b5 b6 b7 b8) (fun _ => True) := by
  simp only [tc, downC, extC, noExpC, noAdvC] at h1 h2 h3 h4 h5 h6 h7 h8 hd he hx hy
  unfold announcement
  generalize hQ : WanPost asPath b1 b2 b3 b4 b5 b6 b7 b8 = Q
  staged_unfold hQ [wanL, wanTree2, WanPost, BaseI, TenI, tc, downC, extC, noExpC, noAdvC]


theorem wanDeliver0 (imp : ImportInfo) (ip : Ip) (net : Prefix) (asPath : AsPath)
    (cs : CommunitySet) (med : Nat) (origin : OriginType)
    (hd : cs.contains downC = false) (he : cs.contains extC = false)
    (has : Bgp.AsPath.containsAs asPath imp.localAs = false)
    (hfab : fabricList.permits net = false)
    (hten : cs.contains (.standard 4266393601) = true ∨ cs.contains (.standard 4266393602) = true ∨
      cs.contains (.standard 4266393603) = true ∨ cs.contains (.standard 4266393604) = true ∨
      cs.contains (.standard 4266393605) = true ∨ cs.contains (.standard 4266393606) = true ∨
      cs.contains (.standard 4266393607) = true ∨ cs.contains (.standard 4266393608) = true) :
    (wanL imp wanTree0).vcImport (announcement ip net asPath cs med origin) (WanGets ip)
      (fun _ => False) := by
  simp only [fabricList] at hfab
  have hd' : cs.contains (.standard 4259840001) = false := hd
  have he' : cs.contains (.standard 4260036609) = false := he
  clear hd he
  unfold announcement
  generalize hQ : WanGets ip = Q
  staged_unfold hQ [wanL, wanTree0, WanGets, fabricList]

theorem wanDeliver1 (imp : ImportInfo) (ip : Ip) (net : Prefix) (asPath : AsPath)
    (cs : CommunitySet) (med : Nat) (origin : OriginType)
    (hd : cs.contains downC = false) (he : cs.contains extC = false)
    (has : Bgp.AsPath.containsAs asPath imp.localAs = false)
    (hfab : fabricList.permits net = false)
    (hten : cs.contains (.standard 4266393601) = true ∨ cs.contains (.standard 4266393602) = true ∨
      cs.contains (.standard 4266393603) = true ∨ cs.contains (.standard 4266393604) = true ∨
      cs.contains (.standard 4266393605) = true ∨ cs.contains (.standard 4266393606) = true ∨
      cs.contains (.standard 4266393607) = true ∨ cs.contains (.standard 4266393608) = true) :
    (wanL imp wanTree1).vcImport (announcement ip net asPath cs med origin) (WanGets ip)
      (fun _ => False) := by
  simp only [fabricList] at hfab
  have hd' : cs.contains (.standard 4259840001) = false := hd
  have he' : cs.contains (.standard 4260036609) = false := he
  clear hd he
  unfold announcement
  generalize hQ : WanGets ip = Q
  staged_unfold hQ [wanL, wanTree1, WanGets, fabricList]

theorem wanDeliver2 (imp : ImportInfo) (ip : Ip) (net : Prefix) (asPath : AsPath)
    (cs : CommunitySet) (med : Nat) (origin : OriginType)
    (hd : cs.contains downC = false) (he : cs.contains extC = false)
    (has : Bgp.AsPath.containsAs asPath imp.localAs = false)
    (hfab : fabricList.permits net = false)
    (hten : cs.contains (.standard 4266393601) = true ∨ cs.contains (.standard 4266393602) = true ∨
      cs.contains (.standard 4266393603) = true ∨ cs.contains (.standard 4266393604) = true ∨
      cs.contains (.standard 4266393605) = true ∨ cs.contains (.standard 4266393606) = true ∨
      cs.contains (.standard 4266393607) = true ∨ cs.contains (.standard 4266393608) = true) :
    (wanL imp wanTree2).vcImport (announcement ip net asPath cs med origin) (WanGets ip)
      (fun _ => False) := by
  simp only [fabricList] at hfab
  have hd' : cs.contains (.standard 4259840001) = false := hd
  have he' : cs.contains (.standard 4260036609) = false := he
  clear hd he
  unfold announcement
  generalize hQ : WanGets ip = Q
  staged_unfold hQ [wanL, wanTree2, WanGets, fabricList]

end FatTree.Exits.K20.Proof
