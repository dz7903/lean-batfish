import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge3_0` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re30up : Regex := re% "^4200003200$"
def re30core0 : Regex := re% "^4200003100 4200003200$"
def re30core1 : Regex := re% "^4200003101 4200003200$"
def re30down0 : Regex := re% "^(4200100000|4200100001) 4200003100 4200003200$"
def re30down1 : Regex := re% "^(4200100002|4200100003) 4200003101 4200003200$"
def re30sib : Regex := re% "^(4200003100|4200003101) 4200003200$"
def re30far : Regex := re% "^(4200000100|4200000101|4200001100|4200001101|4200002100|4200002101) (4200100000|4200100001|4200100002|4200100003) (4200003100|4200003101) 4200003200$"

def dest30 : Dest where
  p := 3
  x := 0
  ta := 3
  tb := 4
  asE := 4200003200
  asA0 := 4200003100
  asA1 := 4200003101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000100, 4200000200, 4200000101, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003201]
  lCore := [4200000100, 4200000200, 4200000101, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201]
  lDown := [4200000200, 4200000201, 4200001200, 4200001201, 4200002200, 4200002201]
  reUp := re30up
  reCore0 := re30core0
  reCore1 := re30core1
  reDown0 := re30down0
  reDown1 := re30down1
  reSib := re30sib
  reFar := re30far

def table30 : LinkTable Lab := dest30.table

set_option smt.classes.ids false in
link_classes vc30 : table30 unfolding [Dest.table, dest30, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
