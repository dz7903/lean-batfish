import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge3_1` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re31up : Regex := re% "^4200003201$"
def re31core0 : Regex := re% "^4200003100 4200003201$"
def re31core1 : Regex := re% "^4200003101 4200003201$"
def re31down0 : Regex := re% "^(4200100000|4200100001) 4200003100 4200003201$"
def re31down1 : Regex := re% "^(4200100002|4200100003) 4200003101 4200003201$"
def re31sib : Regex := re% "^(4200003100|4200003101) 4200003201$"
def re31far : Regex := re% "^(4200000100|4200000101|4200001100|4200001101|4200002100|4200002101) (4200100000|4200100001|4200100002|4200100003) (4200003100|4200003101) 4200003201$"

def dest31 : Dest where
  p := 3
  x := 1
  ta := 7
  tb := 8
  asE := 4200003201
  asA0 := 4200003100
  asA1 := 4200003101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000100, 4200000200, 4200000101, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003200]
  lCore := [4200000100, 4200000200, 4200000101, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201]
  lDown := [4200000200, 4200000201, 4200001200, 4200001201, 4200002200, 4200002201]
  reUp := re31up
  reCore0 := re31core0
  reCore1 := re31core1
  reDown0 := re31down0
  reDown1 := re31down1
  reSib := re31sib
  reFar := re31far

def table31 : LinkTable Lab := dest31.table

set_option smt.classes.ids false in
link_classes vc31 : table31 unfolding [Dest.table, dest31, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
