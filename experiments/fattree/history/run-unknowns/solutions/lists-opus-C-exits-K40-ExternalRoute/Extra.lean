import experiments.fattree.runs.trial.Links

/-!
# The deliveries, and what the AS paths and the export marks of the routes are

A second table of links going down, with conditions on more attributes than `Table`'s:

* the route carries neither `NO_EXPORT` nor `NO_ADVERTISE`;
* its AS path, through its rendering (`InRe`, SMT-LIB regular languages): at a core it holds no
  AS number of the fabric (`Lcore`: no delimited `42dddddddd`); at an aggregation router it is a
  core's AS (`420010dddd`) followed by such a path (`Laggr`).

`keepX` says a link going down keeps these; `delivX B` that a link going down, closed to the
tenants `B`, delivers a route that carries none of them.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def lDigit : RegLan := reRange "0" "9"

def lDelim : RegLan :=
  reUnion (reStr " ") (reUnion (reStr ",") (reUnion (reStr "{") (reUnion (reStr "}")
    (reUnion (reStr "(") (reUnion (reStr ")") (reUnion (reStr "[") (reStr "]")))))))

def lDigits4 : RegLan := reConcat lDigit (reConcat lDigit (reConcat lDigit lDigit))

/-- An AS number of the fabric, as written: `42` and eight digits. -/
def lFab : RegLan := reConcat (reStr "42") (reConcat lDigits4 lDigits4)

/-- A core's AS number, as written: `420010` and four digits. -/
def lCoreAs : RegLan := reConcat (reStr "420010") lDigits4

/-- Renderings with an AS number of the fabric between delimiters. -/
def lBad : RegLan :=
  reConcat (reConcat (reUnion (reStr "") (reConcat reAll lDelim)) lFab)
    (reUnion (reStr "") (reConcat lDelim reAll))

def lCore : RegLan := reComp lBad

def lAggr : RegLan := reConcat lCoreAs (reUnion (reStr "") (reConcat (reStr " ") lCore))

/-- The communities a route must not carry to be exported. -/
def NoMarks (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.communities.contains Bgp.noExport = false ∧
    a.communities.contains Bgp.noAdvertise = false

/-- The AS path of a route held at a core (`core`) or an aggregation router. -/
def PathOk (core : Bool) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ InRe (AsPath.render a.asPath) (if core then lCore else lAggr)

/-- The community of tenant `t`, written as the configurations' literals are. -/
def cTenL : Nat → Community
  | 1 => .standard 4266393601
  | 2 => .standard 4266393602
  | 3 => .standard 4266393603
  | 4 => .standard 4266393604
  | 5 => .standard 4266393605
  | 6 => .standard 4266393606
  | 7 => .standard 4266393607
  | 8 => .standard 4266393608
  | t => cTen t

theorem cTenL_eq (t : Nat) : cTenL t = cTen t := by
  unfold cTenL cTen
  split <;> rfl

/-- The communities `cs` carry none of the tenants `B`. -/
def NoneOf (cs : CommunitySet) : List Nat → Prop
  | [] => True
  | t :: ts => cs.contains (cTenL t) = false ∧ NoneOf cs ts

inductive Lbl2 where
  | keepX (core : Bool)
  | delivX (core : Bool) (B : List Nat) (key : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

def XPre : Lbl2 → Route → Prop
  | .keepX core, r => Shape (!core) r ∧ NoMarks r ∧ PathOk core r
  | .delivX core B _, r => Shape (!core) r ∧ NoMarks r ∧ PathOk core r ∧
      ∃ a, r.bgp = some a ∧ NoneOf a.communities B

def XPost : Lbl2 → Ip → Option Route → Prop
  | .keepX core, _, o => ∀ z, o = some z → NoMarks z ∧ (core = true → PathOk false z)
  | .delivX _ _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip

def XErr : Lbl2 → String → Prop
  | .delivX _ _ _, _ => False
  | _, _ => True

/-- Links whose class of deliveries the solver finds hard: each gets a class of its own
(`sender * 10000 + receiver`). -/
def hardList : List Nat := [10200046, 10190046, 10160046, 10070046, 10050046, 10020046, 10140046, 10210046, 10130046, 10110046, 10650048, 10620048, 10600048, 10630048, 10580048, 10540048, 10550048, 10530048, 10520048, 10510048, 10690049, 10770049, 10710049, 10740049, 10730049, 10700049, 10720049, 10820049, 10850049, 8490057, 8470057, 8600057, 8520057, 8530057, 8540057, 8550057, 8560057, 8610057, 8580057, 8650057, 8640057, 8670057, 8660057, 9610084, 9600084, 9630084, 9690084, 9580084, 9700084, 9640084, 9760084, 9770084, 9780084, 9620084, 9670084, 9650084, 9720084, 9660084, 9970085, 9990085, 10000085, 9960085, 9950085, 9940085, 9920085, 9800085, 9860085, 9880085, 9870085, 9830085, 9850085, 10580088, 10630088, 10610088, 10620088, 10670088, 10510088, 10520088, 10540088, 10500088, 10480088, 9080099, 9100099, 9110099, 9040099, 8930099, 8970099, 8980099, 8990099, 8960099]

def hardKey (s r : Nat) : Nat := if hardList.contains (s * 10000 + r) then s * 10000 + r else 0

/-- The labels of the link from `s` to `r` in the second table. -/
def labels2Of (s r : Nat) : List Lbl2 :=
  let ts := tierOf (configAt snapshot s).hostname
  let tr := tierOf (configAt snapshot r).hostname
  if ts ≤ tr then [] else [.keepX (ts == 2), .delivX (ts == 2) (closedOf s r) (hardKey s r)]

def allLinks2 : List (LinkSpec Lbl2) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    (labels2Of l.sender r.index).map fun lb =>
      { sender := l.sender, receiver := r.index, session := l.session, label := lb }

def table2Of (links : List (LinkSpec Lbl2)) : LinkTable Lbl2 where
  net := none
  cfg := configAt snapshot
  links := links
  Pre := XPre
  Post := XPost
  Err := XErr

def table2 : LinkTable Lbl2 := table2Of allLinks2

/-- The category of a label of the second table. -/
def Lbl2.cat : Lbl2 → Nat
  | .keepX c => if c then 0 else 1
  | .delivX c _ _ => if c then 2 else 3

end FatTree.Exits.K40.Sol
