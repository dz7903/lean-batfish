import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Root

/-!
# The verification conditions of the CB-graph, on one router's update
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The invariant: router `v` keeps the destination within its interface. -/
def Inv (v : Fin n) (x : RouterState) : Prop := KeepsBlockP blk (Iface (role v.val)) x

/-- The converged predicates. -/
def Q (v : Fin n) : Bool → RouterState → Prop
  | false, x => (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (v.val = 12 → ∃ c ∈ x.main, c.network = FatTree.dst ∧ c.bgp = none ∧
        c.protocol = .connected ∧ c.generated = false)
  | true, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ IfaceBgp (role v.val) r

theorem inv_update (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  exact inv_update' v Y x hY

theorem conn_update (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Q v false (network.system.update v Y x) := by
  exact conn_update' v Y x hx

theorem sel_root (v : Fin n) (hv : v.val = 12) (Y : Fin n → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) (hown : Q v false (Y v)) :
    Q v true (network.system.update v Y x) := by
  have hv' : v = i12 := Fin.ext hv
  subst hv'
  exact sel_root' Y x hx hY (hown.2 hv)

theorem sel_edge (e : Edge n Bool) (he : e ∈ edges) (Y : Fin n → RouterState) (x : Input)
    (hx : Open network e.dst x) (hY : ∀ w, Inv w (Y w)) (hsrc : Q e.src true (Y e.src))
    (hown : Q e.dst false (Y e.dst)) :
    Q e.dst true (network.system.update e.dst Y x) := by
  exact sel_edge' e he Y x hx hY hsrc hown.1

end FatTree.Open.K4.Trial
