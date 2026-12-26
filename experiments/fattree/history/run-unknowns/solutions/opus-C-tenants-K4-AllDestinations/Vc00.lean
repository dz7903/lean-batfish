import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge0_0` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re00up : Regex := re% "^4200000200$"
def re00core0 : Regex := re% "^4200000100 4200000200$"
def re00core1 : Regex := re% "^4200000101 4200000200$"
def re00down0 : Regex := re% "^(4200100000|4200100001) 4200000100 4200000200$"
def re00down1 : Regex := re% "^(4200100002|4200100003) 4200000101 4200000200$"
def re00sib : Regex := re% "^(4200000100|4200000101) 4200000200$"
def re00far : Regex := re% "^(4200001100|4200001101|4200002100|4200002101|4200003100|4200003101) (4200100000|4200100001|4200100002|4200100003) (4200000100|4200000101) 4200000200$"

def dest00 : Dest where
  p := 0
  x := 0
  ta := 3
  tb := 5
  asE := 4200000200
  asA0 := 4200000100
  asA1 := 4200000101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000201, 4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lCore := [4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lDown := [4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]
  reUp := re00up
  reCore0 := re00core0
  reCore1 := re00core1
  reDown0 := re00down0
  reDown1 := re00down1
  reSib := re00sib
  reFar := re00far

def table00 : LinkTable Lab := dest00.table

set_option smt.classes.ids false in
link_classes vc00 : table00 unfolding [Dest.table, dest00, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
