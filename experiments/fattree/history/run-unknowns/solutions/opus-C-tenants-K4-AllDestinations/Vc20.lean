import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge2_0` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re20up : Regex := re% "^4200002200$"
def re20core0 : Regex := re% "^4200002100 4200002200$"
def re20core1 : Regex := re% "^4200002101 4200002200$"
def re20down0 : Regex := re% "^(4200100000|4200100001) 4200002100 4200002200$"
def re20down1 : Regex := re% "^(4200100002|4200100003) 4200002101 4200002200$"
def re20sib : Regex := re% "^(4200002100|4200002101) 4200002200$"
def re20far : Regex := re% "^(4200000100|4200000101|4200001100|4200001101|4200003100|4200003101) (4200100000|4200100001|4200100002|4200100003) (4200002100|4200002101) 4200002200$"

def dest20 : Dest where
  p := 2
  x := 0
  ta := 1
  tb := 3
  asE := 4200002200
  asA0 := 4200002100
  asA1 := 4200002101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000100, 4200000200, 4200000101, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lCore := [4200000100, 4200000200, 4200000101, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200003100, 4200003200, 4200003101, 4200003201]
  lDown := [4200000200, 4200000201, 4200001200, 4200001201, 4200003200, 4200003201]
  reUp := re20up
  reCore0 := re20core0
  reCore1 := re20core1
  reDown0 := re20down0
  reDown1 := re20down1
  reSib := re20sib
  reFar := re20far

def table20 : LinkTable Lab := dest20.table

set_option smt.classes.ids false in
link_classes vc20 : table20 unfolding [Dest.table, dest20, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
