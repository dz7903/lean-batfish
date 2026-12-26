#!/bin/bash
# gen.sh p x  -> prints the Vc module for destination edge<p>_<x>
p=$1; x=$2
ten=( "3 5" "1 7" "6 7" "4 5" "1 3" "4 8" "3 4" "7 8" )
set -- ${ten[$((2*p+x))]}; ta=$1; tb=$2
A() { echo $((4200000000+1000*$1+100+$2)); }
E() { echo $((4200000000+1000*$1+200+$2)); }
C() { echo $((4200100000+$1)); }
e=$(E $p $x); a0=$(A $p 0); a1=$(A $p 1)
lup=(); lcore=(); ldown=()
for c in 0 1 2 3; do lup+=($(C $c)); done
for q in 0 1 2 3; do for i in 0 1; do
  if [ $q != $p ]; then lup+=($(A $q $i)); lcore+=($(A $q $i)); ldown+=($(E $q $i)); lcore+=($(E $q $i)); fi
  if [ $(E $q $i) != $e ]; then lup+=($(E $q $i)); fi
done; done
aqs=(); for q in 0 1 2 3; do for i in 0 1; do if [ $q != $p ]; then aqs+=($(A $q $i)); fi; done; done
aq=$(IFS="|"; echo "${aqs[*]}")
join() { local IFS=,; echo "$*" | sed 's/,/, /g'; }
n=$p$x
cat <<EOT
import experiments.fattree.runs.trial.Defs

/-! # The links of the network for the server subnet of \`edge${p}_${x}\` -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def re${n}up : Regex := re% "^${e}\$"
def re${n}core0 : Regex := re% "^${a0} ${e}\$"
def re${n}core1 : Regex := re% "^${a1} ${e}\$"
def re${n}down0 : Regex := re% "^($(C 0)|$(C 1)) ${a0} ${e}\$"
def re${n}down1 : Regex := re% "^($(C 2)|$(C 3)) ${a1} ${e}\$"
def re${n}sib : Regex := re% "^(${a0}|${a1}) ${e}\$"
def re${n}far : Regex := re% "^(${aq}) ($(C 0)|$(C 1)|$(C 2)|$(C 3)) (${a0}|${a1}) ${e}\$"

def dest${n} : Dest where
  p := $p
  x := $x
  ta := $ta
  tb := $tb
  asE := $e
  asA0 := $a0
  asA1 := $a1
  lUp := [$(join ${lup[@]})]
  lCore := [$(join ${lcore[@]})]
  lDown := [$(join ${ldown[@]})]
  reUp := re${n}up
  reCore0 := re${n}core0
  reCore1 := re${n}core1
  reDown0 := re${n}down0
  reDown1 := re${n}down1
  reSib := re${n}sib
  reFar := re${n}far

def table${n} : LinkTable Lab := dest${n}.table

set_option smt.classes.ids false in
link_classes vc${n} : table${n} unfolding [Dest.table, dest${n}, Pre, Post, Err, PR, PB, Learned,
  tenOk, noTen, NonBgp, down, Exportable, NotIn, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Tenants.K4.Sol
EOT
