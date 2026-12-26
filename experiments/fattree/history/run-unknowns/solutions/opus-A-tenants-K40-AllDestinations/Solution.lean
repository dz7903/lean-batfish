import experiments.fattree.spec.tenants.k40.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.K40Global
import experiments.fattree.runs.trial.K40P0
import experiments.fattree.runs.trial.K40P1
import experiments.fattree.runs.trial.K40P2
import experiments.fattree.runs.trial.K40P3
import experiments.fattree.runs.trial.K40P4
import experiments.fattree.runs.trial.K40P5
import experiments.fattree.runs.trial.K40P6
import experiments.fattree.runs.trial.K40P7
import experiments.fattree.runs.trial.K40P8
import experiments.fattree.runs.trial.K40P9
import experiments.fattree.runs.trial.K40P10
import experiments.fattree.runs.trial.K40P11
import experiments.fattree.runs.trial.K40P12
import experiments.fattree.runs.trial.K40P13
import experiments.fattree.runs.trial.K40P14
import experiments.fattree.runs.trial.K40P15
import experiments.fattree.runs.trial.K40P16
import experiments.fattree.runs.trial.K40P17
import experiments.fattree.runs.trial.K40P18
import experiments.fattree.runs.trial.K40P19
import experiments.fattree.runs.trial.K40P20
import experiments.fattree.runs.trial.K40P21
import experiments.fattree.runs.trial.K40P22
import experiments.fattree.runs.trial.K40P23
import experiments.fattree.runs.trial.K40P24
import experiments.fattree.runs.trial.K40P25
import experiments.fattree.runs.trial.K40P26
import experiments.fattree.runs.trial.K40P27
import experiments.fattree.runs.trial.K40P28
import experiments.fattree.runs.trial.K40P29
import experiments.fattree.runs.trial.K40P30
import experiments.fattree.runs.trial.K40P31
import experiments.fattree.runs.trial.K40P32
import experiments.fattree.runs.trial.K40P33
import experiments.fattree.runs.trial.K40P34
import experiments.fattree.runs.trial.K40P35
import experiments.fattree.runs.trial.K40P36
import experiments.fattree.runs.trial.K40P37
import experiments.fattree.runs.trial.K40P38
import experiments.fattree.runs.trial.K40P39

/-!
# Every edge router reaches every server subnet (40 pods)

The proof: `Trial.of_destCheck` (`Gen.lean`, `Sound.lean`) turns the global checks
(`K40Global.lean`) and the certificate of each destination (`K40P<p>.lean`, evaluated by
`native_decide`) into the requirement. See `NOTES.md`.
-/

namespace FatTree.Tenants.K40

open LeanBatfish LeanBatfish.Model

theorem dest_checks (p x : Nat) (hp : p < 40) (hx : x < 20) :
    Trial.destCheck network (Trial.outLinks network) (serverSubnet p x) = true := by
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Trial.K40.pod0 x hx
  · exact Trial.K40.pod1 x hx
  · exact Trial.K40.pod2 x hx
  · exact Trial.K40.pod3 x hx
  · exact Trial.K40.pod4 x hx
  · exact Trial.K40.pod5 x hx
  · exact Trial.K40.pod6 x hx
  · exact Trial.K40.pod7 x hx
  · exact Trial.K40.pod8 x hx
  · exact Trial.K40.pod9 x hx
  · exact Trial.K40.pod10 x hx
  · exact Trial.K40.pod11 x hx
  · exact Trial.K40.pod12 x hx
  · exact Trial.K40.pod13 x hx
  · exact Trial.K40.pod14 x hx
  · exact Trial.K40.pod15 x hx
  · exact Trial.K40.pod16 x hx
  · exact Trial.K40.pod17 x hx
  · exact Trial.K40.pod18 x hx
  · exact Trial.K40.pod19 x hx
  · exact Trial.K40.pod20 x hx
  · exact Trial.K40.pod21 x hx
  · exact Trial.K40.pod22 x hx
  · exact Trial.K40.pod23 x hx
  · exact Trial.K40.pod24 x hx
  · exact Trial.K40.pod25 x hx
  · exact Trial.K40.pod26 x hx
  · exact Trial.K40.pod27 x hx
  · exact Trial.K40.pod28 x hx
  · exact Trial.K40.pod29 x hx
  · exact Trial.K40.pod30 x hx
  · exact Trial.K40.pod31 x hx
  · exact Trial.K40.pod32 x hx
  · exact Trial.K40.pod33 x hx
  · exact Trial.K40.pod34 x hx
  · exact Trial.K40.pod35 x hx
  · exact Trial.K40.pod36 x hx
  · exact Trial.K40.pod37 x hx
  · exact Trial.K40.pod38 x hx
  · exact Trial.K40.pod39 x hx

theorem all_destinations (p x : Nat) (hp : p < 40) (hx : x < 20) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) :=
  Trial.of_destCheck Trial.K40.global (dest_checks p x hp hx)

end FatTree.Tenants.K40
