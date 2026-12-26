import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of `edge0_1` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re01up : Regex := re% "^4200000201$"
def re01core0 : Regex := re% "^4200000100 4200000201$"
def re01core1 : Regex := re% "^4200000101 4200000201$"
def re01down0 : Regex := re% "^(4200100000|4200100001) 4200000100 4200000201$"
def re01down1 : Regex := re% "^(4200100002|4200100003) 4200000101 4200000201$"
def re01sib : Regex := re% "^(4200000100|4200000101) 4200000201$"
def re01far : Regex := re% "^(4200001100|4200001101|4200002100|4200002101|4200003100|4200003101) (4200100000|4200100001|4200100002|4200100003) (4200000100|4200000101) 4200000201$"

def dest01 : Dest where
  p := 0
  x := 1
  ta := 1
  tb := 7
  asE := 4200000201
  asA0 := 4200000100
  asA1 := 4200000101
  lUp := [4200100000, 4200100001, 4200100002, 4200100003, 4200000200, 4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lCore := [4200001100, 4200001200, 4200001101, 4200001201, 4200002100, 4200002200, 4200002101, 4200002201, 4200003100, 4200003200, 4200003101, 4200003201]
  lDown := [4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]
  reUp := re01up
  reCore0 := re01core0
  reCore1 := re01core1
  reDown0 := re01down0
  reDown1 := re01down1
  reSib := re01sib
  reFar := re01far

def table01 : LinkTable Lab := dest01.table

set_option smt.classes.ids false in
link_classes vc01 : table01 unfolding [Dest.table, dest01, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
