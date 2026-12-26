import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge1_1` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re11up : Regex := re% "^4200001201$"
def re11core0 : Regex := re% "^4200001100 4200001201$"
def re11core1 : Regex := re% "^4200001101 4200001201$"
def re11down0 : Regex := re% "^(4200100000|4200100001) 4200001100 4200001201$"
def re11down1 : Regex := re% "^(4200100002|4200100003) 4200001101 4200001201$"
def re11sib : Regex := re% "^(4200001100|4200001101) 4200001201$"
def re11far : Regex := re% "^(4200000100|4200000101|4200002100|4200002101|4200003100|4200003101) (4200100000|4200100001|4200100002|4200100003) (4200001100|4200001101) 4200001201$"

def dest11 : Dest where
  p := 1
  x := 1
  ta := 4
  tb := 5
  asE := 4200001201
  asA0 := 4200001100
  asA1 := 4200001101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000100, 4200000200, 4200000101, 4200000201, 4200001200, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lCore := [4200000100, 4200000200, 4200000101, 4200000201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lDown := [4200000200, 4200000201, 4200002200, 4200002201, 4200003200, 4200003201]
  reUp := re11up
  reCore0 := re11core0
  reCore1 := re11core1
  reDown0 := re11down0
  reDown1 := re11down1
  reSib := re11sib
  reFar := re11far

def table11 : LinkTable Lab := dest11.table

set_option smt.classes.ids false in
link_classes vc11 : table11 unfolding [Dest.table, dest11, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
