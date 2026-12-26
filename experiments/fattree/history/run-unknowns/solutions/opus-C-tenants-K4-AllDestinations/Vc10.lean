import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge1_0` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re10up : Regex := re% "^4200001200$"
def re10core0 : Regex := re% "^4200001100 4200001200$"
def re10core1 : Regex := re% "^4200001101 4200001200$"
def re10down0 : Regex := re% "^(4200100000|4200100001) 4200001100 4200001200$"
def re10down1 : Regex := re% "^(4200100002|4200100003) 4200001101 4200001200$"
def re10sib : Regex := re% "^(4200001100|4200001101) 4200001200$"
def re10far : Regex := re% "^(4200000100|4200000101|4200002100|4200002101|4200003100|4200003101) (4200100000|4200100001|4200100002|4200100003) (4200001100|4200001101) 4200001200$"

def dest10 : Dest where
  p := 1
  x := 0
  ta := 6
  tb := 7
  asE := 4200001200
  asA0 := 4200001100
  asA1 := 4200001101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000100, 4200000200, 4200000101, 4200000201, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lCore := [4200000100, 4200000200, 4200000101, 4200000201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lDown := [4200000200, 4200000201, 4200002200, 4200002201, 4200003200, 4200003201]
  reUp := re10up
  reCore0 := re10core0
  reCore1 := re10core1
  reDown0 := re10down0
  reDown1 := re10down1
  reSib := re10sib
  reFar := re10far

def table10 : LinkTable Lab := dest10.table

set_option smt.classes.ids false in
link_classes vc10 : table10 unfolding [Dest.table, dest10, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
