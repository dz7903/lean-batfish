import LeanBatfishLib

/-!
# Regexes of AS-path renderings

AS numbers: core `c` is 4200100000 + c, aggregation router `aggr<p>_<i>` is
4200000000 + 1000·p + 100 + i, edge router `edge<p>_<x>` is 4200000000 + 1000·p + 200 + x.
So the decimal string of an aggregation router of pod `p` starts with `42000`, then `p` in two
digits, then `1`; an edge router's has `2` there; a core's starts with `4200100`.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Smt

def reEdgePod0 : Regex := re% "^42000002[0-9][0-9]$"
def reEdgePod1 : Regex := re% "^42000012[0-9][0-9]$"
def reEdgePod2 : Regex := re% "^42000022[0-9][0-9]$"
def reEdgePod3 : Regex := re% "^42000032[0-9][0-9]$"
def reEdgePod4 : Regex := re% "^42000042[0-9][0-9]$"
def reEdgePod5 : Regex := re% "^42000052[0-9][0-9]$"
def reEdgePod6 : Regex := re% "^42000062[0-9][0-9]$"
def reEdgePod7 : Regex := re% "^42000072[0-9][0-9]$"
def reEdgePod8 : Regex := re% "^42000082[0-9][0-9]$"
def reEdgePod9 : Regex := re% "^42000092[0-9][0-9]$"
def reEdgePod10 : Regex := re% "^42000102[0-9][0-9]$"
def reEdgePod11 : Regex := re% "^42000112[0-9][0-9]$"
def reEdgePod12 : Regex := re% "^42000122[0-9][0-9]$"
def reEdgePod13 : Regex := re% "^42000132[0-9][0-9]$"
def reEdgePod14 : Regex := re% "^42000142[0-9][0-9]$"
def reEdgePod15 : Regex := re% "^42000152[0-9][0-9]$"
def reEdgePod16 : Regex := re% "^42000162[0-9][0-9]$"
def reEdgePod17 : Regex := re% "^42000172[0-9][0-9]$"
def reEdgePod18 : Regex := re% "^42000182[0-9][0-9]$"
def reEdgePod19 : Regex := re% "^42000192[0-9][0-9]$"
def reEdgePod20 : Regex := re% "^42000202[0-9][0-9]$"
def reEdgePod21 : Regex := re% "^42000212[0-9][0-9]$"
def reEdgePod22 : Regex := re% "^42000222[0-9][0-9]$"
def reEdgePod23 : Regex := re% "^42000232[0-9][0-9]$"
def reEdgePod24 : Regex := re% "^42000242[0-9][0-9]$"
def reEdgePod25 : Regex := re% "^42000252[0-9][0-9]$"
def reEdgePod26 : Regex := re% "^42000262[0-9][0-9]$"
def reEdgePod27 : Regex := re% "^42000272[0-9][0-9]$"
def reEdgePod28 : Regex := re% "^42000282[0-9][0-9]$"
def reEdgePod29 : Regex := re% "^42000292[0-9][0-9]$"
def reEdgePod30 : Regex := re% "^42000302[0-9][0-9]$"
def reEdgePod31 : Regex := re% "^42000312[0-9][0-9]$"
def reEdgePod32 : Regex := re% "^42000322[0-9][0-9]$"
def reEdgePod33 : Regex := re% "^42000332[0-9][0-9]$"
def reEdgePod34 : Regex := re% "^42000342[0-9][0-9]$"
def reEdgePod35 : Regex := re% "^42000352[0-9][0-9]$"
def reEdgePod36 : Regex := re% "^42000362[0-9][0-9]$"
def reEdgePod37 : Regex := re% "^42000372[0-9][0-9]$"
def reEdgePod38 : Regex := re% "^42000382[0-9][0-9]$"
def reEdgePod39 : Regex := re% "^42000392[0-9][0-9]$"

/-- A path of one edge router of pod `p`. -/
def reEdgePod : Nat → Regex
  | 0 => reEdgePod0
  | 1 => reEdgePod1
  | 2 => reEdgePod2
  | 3 => reEdgePod3
  | 4 => reEdgePod4
  | 5 => reEdgePod5
  | 6 => reEdgePod6
  | 7 => reEdgePod7
  | 8 => reEdgePod8
  | 9 => reEdgePod9
  | 10 => reEdgePod10
  | 11 => reEdgePod11
  | 12 => reEdgePod12
  | 13 => reEdgePod13
  | 14 => reEdgePod14
  | 15 => reEdgePod15
  | 16 => reEdgePod16
  | 17 => reEdgePod17
  | 18 => reEdgePod18
  | 19 => reEdgePod19
  | 20 => reEdgePod20
  | 21 => reEdgePod21
  | 22 => reEdgePod22
  | 23 => reEdgePod23
  | 24 => reEdgePod24
  | 25 => reEdgePod25
  | 26 => reEdgePod26
  | 27 => reEdgePod27
  | 28 => reEdgePod28
  | 29 => reEdgePod29
  | 30 => reEdgePod30
  | 31 => reEdgePod31
  | 32 => reEdgePod32
  | 33 => reEdgePod33
  | 34 => reEdgePod34
  | 35 => reEdgePod35
  | 36 => reEdgePod36
  | 37 => reEdgePod37
  | 38 => reEdgePod38
  | 39 => reEdgePod39
  | _ => .empty

def reEdgeIdx0 : Regex := re% "^42000[0-9][0-9]200$"
def reEdgeIdx1 : Regex := re% "^42000[0-9][0-9]201$"
def reEdgeIdx2 : Regex := re% "^42000[0-9][0-9]202$"
def reEdgeIdx3 : Regex := re% "^42000[0-9][0-9]203$"
def reEdgeIdx4 : Regex := re% "^42000[0-9][0-9]204$"
def reEdgeIdx5 : Regex := re% "^42000[0-9][0-9]205$"
def reEdgeIdx6 : Regex := re% "^42000[0-9][0-9]206$"
def reEdgeIdx7 : Regex := re% "^42000[0-9][0-9]207$"
def reEdgeIdx8 : Regex := re% "^42000[0-9][0-9]208$"
def reEdgeIdx9 : Regex := re% "^42000[0-9][0-9]209$"
def reEdgeIdx10 : Regex := re% "^42000[0-9][0-9]210$"
def reEdgeIdx11 : Regex := re% "^42000[0-9][0-9]211$"
def reEdgeIdx12 : Regex := re% "^42000[0-9][0-9]212$"
def reEdgeIdx13 : Regex := re% "^42000[0-9][0-9]213$"
def reEdgeIdx14 : Regex := re% "^42000[0-9][0-9]214$"
def reEdgeIdx15 : Regex := re% "^42000[0-9][0-9]215$"
def reEdgeIdx16 : Regex := re% "^42000[0-9][0-9]216$"
def reEdgeIdx17 : Regex := re% "^42000[0-9][0-9]217$"
def reEdgeIdx18 : Regex := re% "^42000[0-9][0-9]218$"
def reEdgeIdx19 : Regex := re% "^42000[0-9][0-9]219$"

/-- A path of one edge router of index `x`. -/
def reEdgeIdx : Nat → Regex
  | 0 => reEdgeIdx0
  | 1 => reEdgeIdx1
  | 2 => reEdgeIdx2
  | 3 => reEdgeIdx3
  | 4 => reEdgeIdx4
  | 5 => reEdgeIdx5
  | 6 => reEdgeIdx6
  | 7 => reEdgeIdx7
  | 8 => reEdgeIdx8
  | 9 => reEdgeIdx9
  | 10 => reEdgeIdx10
  | 11 => reEdgeIdx11
  | 12 => reEdgeIdx12
  | 13 => reEdgeIdx13
  | 14 => reEdgeIdx14
  | 15 => reEdgeIdx15
  | 16 => reEdgeIdx16
  | 17 => reEdgeIdx17
  | 18 => reEdgeIdx18
  | 19 => reEdgeIdx19
  | _ => .empty

def reAEPod0 : Regex := re% "^42000001[0-9][0-9] 42000002[0-9][0-9]$"
def reAEPod1 : Regex := re% "^42000011[0-9][0-9] 42000012[0-9][0-9]$"
def reAEPod2 : Regex := re% "^42000021[0-9][0-9] 42000022[0-9][0-9]$"
def reAEPod3 : Regex := re% "^42000031[0-9][0-9] 42000032[0-9][0-9]$"
def reAEPod4 : Regex := re% "^42000041[0-9][0-9] 42000042[0-9][0-9]$"
def reAEPod5 : Regex := re% "^42000051[0-9][0-9] 42000052[0-9][0-9]$"
def reAEPod6 : Regex := re% "^42000061[0-9][0-9] 42000062[0-9][0-9]$"
def reAEPod7 : Regex := re% "^42000071[0-9][0-9] 42000072[0-9][0-9]$"
def reAEPod8 : Regex := re% "^42000081[0-9][0-9] 42000082[0-9][0-9]$"
def reAEPod9 : Regex := re% "^42000091[0-9][0-9] 42000092[0-9][0-9]$"
def reAEPod10 : Regex := re% "^42000101[0-9][0-9] 42000102[0-9][0-9]$"
def reAEPod11 : Regex := re% "^42000111[0-9][0-9] 42000112[0-9][0-9]$"
def reAEPod12 : Regex := re% "^42000121[0-9][0-9] 42000122[0-9][0-9]$"
def reAEPod13 : Regex := re% "^42000131[0-9][0-9] 42000132[0-9][0-9]$"
def reAEPod14 : Regex := re% "^42000141[0-9][0-9] 42000142[0-9][0-9]$"
def reAEPod15 : Regex := re% "^42000151[0-9][0-9] 42000152[0-9][0-9]$"
def reAEPod16 : Regex := re% "^42000161[0-9][0-9] 42000162[0-9][0-9]$"
def reAEPod17 : Regex := re% "^42000171[0-9][0-9] 42000172[0-9][0-9]$"
def reAEPod18 : Regex := re% "^42000181[0-9][0-9] 42000182[0-9][0-9]$"
def reAEPod19 : Regex := re% "^42000191[0-9][0-9] 42000192[0-9][0-9]$"
def reAEPod20 : Regex := re% "^42000201[0-9][0-9] 42000202[0-9][0-9]$"
def reAEPod21 : Regex := re% "^42000211[0-9][0-9] 42000212[0-9][0-9]$"
def reAEPod22 : Regex := re% "^42000221[0-9][0-9] 42000222[0-9][0-9]$"
def reAEPod23 : Regex := re% "^42000231[0-9][0-9] 42000232[0-9][0-9]$"
def reAEPod24 : Regex := re% "^42000241[0-9][0-9] 42000242[0-9][0-9]$"
def reAEPod25 : Regex := re% "^42000251[0-9][0-9] 42000252[0-9][0-9]$"
def reAEPod26 : Regex := re% "^42000261[0-9][0-9] 42000262[0-9][0-9]$"
def reAEPod27 : Regex := re% "^42000271[0-9][0-9] 42000272[0-9][0-9]$"
def reAEPod28 : Regex := re% "^42000281[0-9][0-9] 42000282[0-9][0-9]$"
def reAEPod29 : Regex := re% "^42000291[0-9][0-9] 42000292[0-9][0-9]$"
def reAEPod30 : Regex := re% "^42000301[0-9][0-9] 42000302[0-9][0-9]$"
def reAEPod31 : Regex := re% "^42000311[0-9][0-9] 42000312[0-9][0-9]$"
def reAEPod32 : Regex := re% "^42000321[0-9][0-9] 42000322[0-9][0-9]$"
def reAEPod33 : Regex := re% "^42000331[0-9][0-9] 42000332[0-9][0-9]$"
def reAEPod34 : Regex := re% "^42000341[0-9][0-9] 42000342[0-9][0-9]$"
def reAEPod35 : Regex := re% "^42000351[0-9][0-9] 42000352[0-9][0-9]$"
def reAEPod36 : Regex := re% "^42000361[0-9][0-9] 42000362[0-9][0-9]$"
def reAEPod37 : Regex := re% "^42000371[0-9][0-9] 42000372[0-9][0-9]$"
def reAEPod38 : Regex := re% "^42000381[0-9][0-9] 42000382[0-9][0-9]$"
def reAEPod39 : Regex := re% "^42000391[0-9][0-9] 42000392[0-9][0-9]$"

/-- A path of an aggregation router and an edge router, both of pod `p`. -/
def reAEPod : Nat → Regex
  | 0 => reAEPod0
  | 1 => reAEPod1
  | 2 => reAEPod2
  | 3 => reAEPod3
  | 4 => reAEPod4
  | 5 => reAEPod5
  | 6 => reAEPod6
  | 7 => reAEPod7
  | 8 => reAEPod8
  | 9 => reAEPod9
  | 10 => reAEPod10
  | 11 => reAEPod11
  | 12 => reAEPod12
  | 13 => reAEPod13
  | 14 => reAEPod14
  | 15 => reAEPod15
  | 16 => reAEPod16
  | 17 => reAEPod17
  | 18 => reAEPod18
  | 19 => reAEPod19
  | 20 => reAEPod20
  | 21 => reAEPod21
  | 22 => reAEPod22
  | 23 => reAEPod23
  | 24 => reAEPod24
  | 25 => reAEPod25
  | 26 => reAEPod26
  | 27 => reAEPod27
  | 28 => reAEPod28
  | 29 => reAEPod29
  | 30 => reAEPod30
  | 31 => reAEPod31
  | 32 => reAEPod32
  | 33 => reAEPod33
  | 34 => reAEPod34
  | 35 => reAEPod35
  | 36 => reAEPod36
  | 37 => reAEPod37
  | 38 => reAEPod38
  | 39 => reAEPod39
  | _ => .empty

def reIdx0 : Regex := re% "^42000[0-9][0-9]100 "
def reIdx1 : Regex := re% "^42000[0-9][0-9]101 "
def reIdx2 : Regex := re% "^42000[0-9][0-9]102 "
def reIdx3 : Regex := re% "^42000[0-9][0-9]103 "
def reIdx4 : Regex := re% "^42000[0-9][0-9]104 "
def reIdx5 : Regex := re% "^42000[0-9][0-9]105 "
def reIdx6 : Regex := re% "^42000[0-9][0-9]106 "
def reIdx7 : Regex := re% "^42000[0-9][0-9]107 "
def reIdx8 : Regex := re% "^42000[0-9][0-9]108 "
def reIdx9 : Regex := re% "^42000[0-9][0-9]109 "
def reIdx10 : Regex := re% "^42000[0-9][0-9]110 "
def reIdx11 : Regex := re% "^42000[0-9][0-9]111 "
def reIdx12 : Regex := re% "^42000[0-9][0-9]112 "
def reIdx13 : Regex := re% "^42000[0-9][0-9]113 "
def reIdx14 : Regex := re% "^42000[0-9][0-9]114 "
def reIdx15 : Regex := re% "^42000[0-9][0-9]115 "
def reIdx16 : Regex := re% "^42000[0-9][0-9]116 "
def reIdx17 : Regex := re% "^42000[0-9][0-9]117 "
def reIdx18 : Regex := re% "^42000[0-9][0-9]118 "
def reIdx19 : Regex := re% "^42000[0-9][0-9]119 "

/-- A path that starts with an aggregation router of index `i`. -/
def reIdx : Nat → Regex
  | 0 => reIdx0
  | 1 => reIdx1
  | 2 => reIdx2
  | 3 => reIdx3
  | 4 => reIdx4
  | 5 => reIdx5
  | 6 => reIdx6
  | 7 => reIdx7
  | 8 => reIdx8
  | 9 => reIdx9
  | 10 => reIdx10
  | 11 => reIdx11
  | 12 => reIdx12
  | 13 => reIdx13
  | 14 => reIdx14
  | 15 => reIdx15
  | 16 => reIdx16
  | 17 => reIdx17
  | 18 => reIdx18
  | 19 => reIdx19
  | _ => .empty

def reCAEPod0 : Regex := re% "^4200100[0-9][0-9][0-9] 42000001[0-9][0-9] 42000002[0-9][0-9]$"
def reCAEPod1 : Regex := re% "^4200100[0-9][0-9][0-9] 42000011[0-9][0-9] 42000012[0-9][0-9]$"
def reCAEPod2 : Regex := re% "^4200100[0-9][0-9][0-9] 42000021[0-9][0-9] 42000022[0-9][0-9]$"
def reCAEPod3 : Regex := re% "^4200100[0-9][0-9][0-9] 42000031[0-9][0-9] 42000032[0-9][0-9]$"
def reCAEPod4 : Regex := re% "^4200100[0-9][0-9][0-9] 42000041[0-9][0-9] 42000042[0-9][0-9]$"
def reCAEPod5 : Regex := re% "^4200100[0-9][0-9][0-9] 42000051[0-9][0-9] 42000052[0-9][0-9]$"
def reCAEPod6 : Regex := re% "^4200100[0-9][0-9][0-9] 42000061[0-9][0-9] 42000062[0-9][0-9]$"
def reCAEPod7 : Regex := re% "^4200100[0-9][0-9][0-9] 42000071[0-9][0-9] 42000072[0-9][0-9]$"
def reCAEPod8 : Regex := re% "^4200100[0-9][0-9][0-9] 42000081[0-9][0-9] 42000082[0-9][0-9]$"
def reCAEPod9 : Regex := re% "^4200100[0-9][0-9][0-9] 42000091[0-9][0-9] 42000092[0-9][0-9]$"
def reCAEPod10 : Regex := re% "^4200100[0-9][0-9][0-9] 42000101[0-9][0-9] 42000102[0-9][0-9]$"
def reCAEPod11 : Regex := re% "^4200100[0-9][0-9][0-9] 42000111[0-9][0-9] 42000112[0-9][0-9]$"
def reCAEPod12 : Regex := re% "^4200100[0-9][0-9][0-9] 42000121[0-9][0-9] 42000122[0-9][0-9]$"
def reCAEPod13 : Regex := re% "^4200100[0-9][0-9][0-9] 42000131[0-9][0-9] 42000132[0-9][0-9]$"
def reCAEPod14 : Regex := re% "^4200100[0-9][0-9][0-9] 42000141[0-9][0-9] 42000142[0-9][0-9]$"
def reCAEPod15 : Regex := re% "^4200100[0-9][0-9][0-9] 42000151[0-9][0-9] 42000152[0-9][0-9]$"
def reCAEPod16 : Regex := re% "^4200100[0-9][0-9][0-9] 42000161[0-9][0-9] 42000162[0-9][0-9]$"
def reCAEPod17 : Regex := re% "^4200100[0-9][0-9][0-9] 42000171[0-9][0-9] 42000172[0-9][0-9]$"
def reCAEPod18 : Regex := re% "^4200100[0-9][0-9][0-9] 42000181[0-9][0-9] 42000182[0-9][0-9]$"
def reCAEPod19 : Regex := re% "^4200100[0-9][0-9][0-9] 42000191[0-9][0-9] 42000192[0-9][0-9]$"
def reCAEPod20 : Regex := re% "^4200100[0-9][0-9][0-9] 42000201[0-9][0-9] 42000202[0-9][0-9]$"
def reCAEPod21 : Regex := re% "^4200100[0-9][0-9][0-9] 42000211[0-9][0-9] 42000212[0-9][0-9]$"
def reCAEPod22 : Regex := re% "^4200100[0-9][0-9][0-9] 42000221[0-9][0-9] 42000222[0-9][0-9]$"
def reCAEPod23 : Regex := re% "^4200100[0-9][0-9][0-9] 42000231[0-9][0-9] 42000232[0-9][0-9]$"
def reCAEPod24 : Regex := re% "^4200100[0-9][0-9][0-9] 42000241[0-9][0-9] 42000242[0-9][0-9]$"
def reCAEPod25 : Regex := re% "^4200100[0-9][0-9][0-9] 42000251[0-9][0-9] 42000252[0-9][0-9]$"
def reCAEPod26 : Regex := re% "^4200100[0-9][0-9][0-9] 42000261[0-9][0-9] 42000262[0-9][0-9]$"
def reCAEPod27 : Regex := re% "^4200100[0-9][0-9][0-9] 42000271[0-9][0-9] 42000272[0-9][0-9]$"
def reCAEPod28 : Regex := re% "^4200100[0-9][0-9][0-9] 42000281[0-9][0-9] 42000282[0-9][0-9]$"
def reCAEPod29 : Regex := re% "^4200100[0-9][0-9][0-9] 42000291[0-9][0-9] 42000292[0-9][0-9]$"
def reCAEPod30 : Regex := re% "^4200100[0-9][0-9][0-9] 42000301[0-9][0-9] 42000302[0-9][0-9]$"
def reCAEPod31 : Regex := re% "^4200100[0-9][0-9][0-9] 42000311[0-9][0-9] 42000312[0-9][0-9]$"
def reCAEPod32 : Regex := re% "^4200100[0-9][0-9][0-9] 42000321[0-9][0-9] 42000322[0-9][0-9]$"
def reCAEPod33 : Regex := re% "^4200100[0-9][0-9][0-9] 42000331[0-9][0-9] 42000332[0-9][0-9]$"
def reCAEPod34 : Regex := re% "^4200100[0-9][0-9][0-9] 42000341[0-9][0-9] 42000342[0-9][0-9]$"
def reCAEPod35 : Regex := re% "^4200100[0-9][0-9][0-9] 42000351[0-9][0-9] 42000352[0-9][0-9]$"
def reCAEPod36 : Regex := re% "^4200100[0-9][0-9][0-9] 42000361[0-9][0-9] 42000362[0-9][0-9]$"
def reCAEPod37 : Regex := re% "^4200100[0-9][0-9][0-9] 42000371[0-9][0-9] 42000372[0-9][0-9]$"
def reCAEPod38 : Regex := re% "^4200100[0-9][0-9][0-9] 42000381[0-9][0-9] 42000382[0-9][0-9]$"
def reCAEPod39 : Regex := re% "^4200100[0-9][0-9][0-9] 42000391[0-9][0-9] 42000392[0-9][0-9]$"

/-- A path of a core, then an aggregation router and an edge router of pod `p`. -/
def reCAEPod : Nat → Regex
  | 0 => reCAEPod0
  | 1 => reCAEPod1
  | 2 => reCAEPod2
  | 3 => reCAEPod3
  | 4 => reCAEPod4
  | 5 => reCAEPod5
  | 6 => reCAEPod6
  | 7 => reCAEPod7
  | 8 => reCAEPod8
  | 9 => reCAEPod9
  | 10 => reCAEPod10
  | 11 => reCAEPod11
  | 12 => reCAEPod12
  | 13 => reCAEPod13
  | 14 => reCAEPod14
  | 15 => reCAEPod15
  | 16 => reCAEPod16
  | 17 => reCAEPod17
  | 18 => reCAEPod18
  | 19 => reCAEPod19
  | 20 => reCAEPod20
  | 21 => reCAEPod21
  | 22 => reCAEPod22
  | 23 => reCAEPod23
  | 24 => reCAEPod24
  | 25 => reCAEPod25
  | 26 => reCAEPod26
  | 27 => reCAEPod27
  | 28 => reCAEPod28
  | 29 => reCAEPod29
  | 30 => reCAEPod30
  | 31 => reCAEPod31
  | 32 => reCAEPod32
  | 33 => reCAEPod33
  | 34 => reCAEPod34
  | 35 => reCAEPod35
  | 36 => reCAEPod36
  | 37 => reCAEPod37
  | 38 => reCAEPod38
  | 39 => reCAEPod39
  | _ => .empty

end FatTree.Sol
