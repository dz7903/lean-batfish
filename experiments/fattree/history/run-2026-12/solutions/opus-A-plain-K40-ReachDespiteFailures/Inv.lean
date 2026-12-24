import experiments.fattree.runs.trial.Paths

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {P : Params}

/-- A good best path for the destination at router `i`. -/
def GoodR (P : Params) (i : Nat) (y : Route) : Prop :=
  y.generated = false ∧ ∃ a L, y.bgp = some a ∧ a.communities = {} ∧ a.asPath = pathOf L ∧
    okN P.dist L ∧ P.D i ≤ L.length ∧ (i = P.e00.val → y = P.y0)

/-- The base routes of router number `i`. -/
def baseOf (P : Params) (i : Nat) : Array Route := (P.N.routers[i]?.map (·.base)).getD #[]

theorem baseOf_fin (i : Fin P.N.size) : baseOf P i.val = P.N.routers[i.val].base := by
  simp [baseOf]

/-- The invariant of router `i`. -/
def Inv (P : Params) (i : Nat) (x : RouterState) : Prop :=
  (∀ m ∈ x.main, m.network = P.dst → m.isBgpRoute = true ∨ m ∈ baseOf P i) ∧
  (∀ y ∈ x.bgpBest, y.network = P.dst → GoodR P i y)

theorem inv_empty (i : Nat) : Inv P i {} := by
  constructor <;> simp

/-- The shape of a route received over link `l` with AS path `L`. -/
structure RecvShape (l : BgpLink) (y : Route) (L : List Nat) : Prop where
  gen : y.generated = false
  nr : y.nonRouting = false
  proto : y.protocol = .bgp
  bgp : ∃ b, y.bgp = some b ∧ b.weight = 0 ∧ b.localPreference = 100 ∧
    b.originMechanism = .learned ∧ b.receivedFrom = .ip l.session.remoteIp ∧
    b.communities = {} ∧ b.asPath = pathOf L

theorem states_inv (Y : Fin P.N.size → RouterState) (hY : ∀ j : Fin P.N.size, Inv P j.val (Y j))
    (n : Nat) : Inv P n (P.N.states Y n) := by
  unfold Network.states
  split
  · exact hY _
  · exact inv_empty n

theorem sender_eq {i : Fin P.N.size} {l : BgpLink} (hl : LinkOK P i l) {k : Router}
    (hk : P.N.routers[l.sender]? = some k) : k = P.N.routers[l.sender]! := by
  rw [getElem!_pos P.N.routers l.sender hl.lt]
  rw [getElem?_pos P.N.routers l.sender hl.lt] at hk
  exact (Option.some.inj hk).symm

/-- What a router receives for the destination from a neighbor. -/
theorem recv_facts (hH : Hyps P) {i : Fin P.N.size} (Y : Fin P.N.size → RouterState)
    (hY : ∀ j : Fin P.N.size, Inv P j.val (Y j)) {l : BgpLink} (hl : l ∈ P.N.routers[i.val].bgpLinks)
    {k : Router} (hk : P.N.routers[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (P.N.states Y l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    {y : Route} (hy : Bgp.importRoute P.N.routers[i.val].config l.session x = .ok (some y))
    (hdst : y.network = P.dst) :
    ∃ L, okN P.dist L ∧ P.D l.sender ≤ L.length ∧
      (∃ w ∈ (P.N.states Y l.sender).bgpBest, w.network = P.dst ∧ w.asPath = pathOf L) ∧
      RecvShape l y (rAsN P.N l.sender :: L) ∧ rAsN P.N i.val ∉ (rAsN P.N l.sender :: L) := by
  have hL := (hH.routers i).links l hl
  have hk' := sender_eq hL hk
  subst hk'
  have hks := hH.routers ⟨l.sender, hL.lt⟩
  have hrib : (P.N.routers[l.sender]!).config.exportBgpFromBgpRib = true := by
    rw [getElem!_pos P.N.routers l.sender hL.lt]; exact hks.ribExport
  obtain ⟨w, hw, hwx⟩ := exports_from hxs hrib hL.noAddPath
    (by simpa using hL.noGen) hx
  have hxn := (exportRoute_network hwx).1
  have hyn := (importRoute_network hy).1
  have hwd : w.network = P.dst := by rw [← hxn, ← hyn, hdst]
  obtain ⟨hgen, a, L, hb, hcomm, hpath, hok, hD, _⟩ :=
    (states_inv Y hY l.sender).2 w hw hwd
  rw [export_eq hL.plain hb hcomm] at hwx
  have hxe := (Except.ok.inj hwx)
  cases hxe
  obtain ⟨a', nh, hb', hc, hnh, rfl⟩ := import_inv hL.ebgp hL.noImp hy
  simp only [sentRoute, preRoute] at hb'
  cases hb'
  have hloc : l.session.reverse.localAs = rAsN P.N l.sender := hL.remoteAs
  refine ⟨L, hok, hD, ⟨w, hw, hwd, by simp [Route.asPath, hb, hpath]⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [recvRoute, sentRoute, preRoute, hgen]
  · simp [recvRoute, sentRoute, preRoute]
  · simp [recvRoute]
  · refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [hpath, hloc, pathOf_cons]
  · intro hmem
    have h2 : Bgp.AsPath.containsAs (pathOf (rAsN P.N l.sender :: L)) l.session.localAs = true := by
      rw [hL.localAs]; exact (containsAs_pathOf _ _).mpr hmem
    change Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ a.asPath) l.session.localAs = false at hc
    rw [hpath, hloc, pathOf_cons] at hc
    rw [hc] at h2; cases h2

end FatTreeProof
