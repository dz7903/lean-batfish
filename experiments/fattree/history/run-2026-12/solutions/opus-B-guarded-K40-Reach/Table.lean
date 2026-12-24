import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.runs.trial.Proof

/-!
# The origin and the table of routes, for the fat tree with 40 pods (policy `guarded`)

`reachTable` lists the routes each router may hold for the destination; the checks
(`Chunk*.lean`, `Graph.lean`) verify that it is closed under updates.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

/-- `edge0_0`, the origin of the destination. -/
def reachOrigin : Fin network.size := ⟨1200, by native_decide⟩

/-- The routes each router may hold for the destination. -/
def reachTable : Array (Array Route) :=
  (FatTree.ReachCB.iterD network (FatTree.ReachCB.skipEdges network 1200) 6).1

/-- The chunks of routers whose checks are evaluated separately (in parallel modules). -/
def reachChunks : List (Nat × Nat) :=
  [(0, 80), (80, 160), (160, 240), (240, 320), (320, 400), (400, 480), (480, 560), (560, 640),
   (640, 720), (720, 800), (800, 1000), (1000, 1200), (1200, 1400), (1400, 1600), (1600, 1800),
   (1800, 2000)]

end FatTree.Guarded.K40
