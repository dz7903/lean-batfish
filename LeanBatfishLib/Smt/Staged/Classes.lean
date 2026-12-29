import LeanBatfishLib.Smt.Staged.Link
import LeanBatfishLib.Smt.Vc

/-!
# Verification conditions of all the links of a network, by classes

A network has one verification condition per BGP link and per condition asked of it, and most
of them say the same thing: the links between routers of the same two roles run the same
policies and differ only in what identifies the routers: AS numbers, addresses, router ids. This
file proves the conditions of all the links of a table from one condition per *class* of links:

* a `LinkTable` lists the links, each with a label, and gives the precondition, the
  postcondition and the condition on errors of a link as functions of its label (`Pre`, `Post`,
  `Err`); `LinkTable.Vc` is the condition of one link, a triple about `transfer` (or
  `transferMain`) on the routers' configurations;
* a `LinkClass` is a residual of a link (`LinkRes`) as a function of the identifiers
  (`Ids`), with a condition `side` on them; `LinkClass.Ok` is its verification condition for every
  identifiers that satisfy `side`, a proposition about a route for the SMT solver;
* `LinkTable.covers` checks by computation that a link's residual is a class's at the link's own
  identifiers, which satisfy `side`; `LinkTable.vc_of_classes` concludes.

So the solver runs once per class, and what is done per link (computing its residual, comparing
it with the class) is compiled code under one `native_decide`. The command `link_classes`
(`LeanBatfishLib.Smt.Staged.ClassesTactic`) finds the classes of a table, proves them and
concludes.
-/

namespace LeanBatfish.Staged

open LeanBatfish LeanBatfish.Policy Std.WP

/-! ## Identifiers -/

/-- The values that identify the routers of a link in its residual: numbers (AS numbers,
cluster ids) and addresses; and the communities its policies add, which often tag the place a route
passed. -/
structure Ids where
  nats : Array Nat := #[]
  ips : Array Ip := #[]
  comms : Array Community := #[]
  deriving DecidableEq, Inhabited, Repr

def Ids.nat (ρ : Ids) (n : Nat) : Ids := if ρ.nats.contains n then ρ else { ρ with nats := ρ.nats.push n }
def Ids.ip (ρ : Ids) (i : Ip) : Ids := if ρ.ips.contains i then ρ else { ρ with ips := ρ.ips.push i }

def Ids.comm (ρ : Ids) (c : Community) : Ids :=
  if ρ.comms.contains c then ρ else { ρ with comms := ρ.comms.push c }

/-- The communities a set expression adds. -/
def CSet.ids : CSet → Ids → Ids
  | .lit cs, ρ => cs.foldl Ids.comm ρ
  | .cons h t, ρ => t.ids (h.ids ρ)
  | .union p, ρ => p.ids ρ
  | .input, ρ | .nil, ρ => ρ

/-- The identifiers a residual program writes: prepended AS numbers, next-hop addresses and added
communities. -/
def Tree.ids {α : Type} : Tree α → Ids → Ids
  | .ret _, ρ | .fail _, ρ | .unsupported _, ρ => ρ
  | .ite _ t f, ρ => f.ids (t.ids ρ)
  | .act (.prepend asns) k, ρ => k.ids (asns.foldl Ids.nat ρ)
  | .act (.setNextHop (.ip i)) k, ρ => k.ids (ρ.ip i)
  | .act (.setComm _ cs) k, ρ => k.ids (cs.ids ρ)
  | .act _ k, ρ => k.ids ρ

/-- The AS numbers a residual program writes into an AS path that then has them more than once:
those it prepends several times in one step, and `own`, the sender's AS, which the export
prepends once more. A drained router does both (`set as-path prepend 65001 65001`). -/
def Tree.repeated {α : Type} (own : Nat) : Tree α → Array Nat → Array Nat
  | .ite _ t f, acc => f.repeated own (t.repeated own acc)
  | .act (.prepend asns) k, acc =>
    k.repeated own (asns.foldl (fun acc a =>
      if (asns.count a > 1 || a == own) && !acc.contains a then acc.push a else acc) acc)
  | .act _ k, acc => k.repeated own acc
  | _, acc => acc

/-- The identifiers of a link's residual, each once, in a fixed order of the positions they
stand at: the sessions' AS numbers, cluster ids and addresses, then what the policies prepend
and set as next hop. An AS number that the link writes more than once into a path
(`Tree.repeated`) is not an identifier: it stays as it is, and the links of routers that do so
with different AS numbers are of different classes. As a variable its string would stand
several times in one AS path, and string solvers decide little about a word with a repeated
variable. -/
def LinkRes.ids (L : LinkRes) : Ids :=
  let ρ : Ids := {}
  let ρ := ((ρ.nat L.post.localAs).nat L.imp.localAs).nat L.pre.remoteAs
  let ρ := L.pre.receiverIds.foldl Ids.nat ρ
  let ρ := match L.pre.clusterId with
    | some c => ρ.nat c
    | none => ρ
  let ρ := ((((((ρ.ip L.post.localIp).ip L.imp.remoteIp).ip L.pre.remoteIp).ip L.main.localIp).ip
    L.main.routerId).ip L.pre.localRouterId).ip L.pre.remoteRouterId
  let ρ := L.exp.ids ρ
  let ρ := match L.impPolicy with
    | some t => t.ids ρ
    | none => ρ
  let fixed := match L.impPolicy with
    | some t => t.repeated L.imp.localAs (L.exp.repeated L.post.localAs #[])
    | none => L.exp.repeated L.post.localAs #[]
  { ρ with nats := ρ.nats.filter (!fixed.contains ·) }

/-- A set expression with the communities it adds renamed. -/
def CSet.rename (h : Community → Community) : CSet → CSet
  | .lit cs => .lit (cs.map h)
  | .cons a b => .cons (a.rename h) (b.rename h)
  | .union p => .union (p.rename h)
  | s => s

/-- A residual program with its identifiers renamed. -/
def Tree.rename {α : Type} (f : Nat → Nat) (g : Ip → Ip) (h : Community → Community) : Tree α → Tree α
  | .ite c t e => .ite c (t.rename f g h) (e.rename f g h)
  | .act (.prepend asns) k => .act (.prepend (asns.map f)) (k.rename f g h)
  | .act (.setNextHop (.ip i)) k => .act (.setNextHop (.ip (g i))) (k.rename f g h)
  | .act (.setComm b cs) k => .act (.setComm b (cs.rename h)) (k.rename f g h)
  | .act a k => .act a (k.rename f g h)
  | t => t

/-- The communities that a test asks for. -/
def CTest.asked : CTest → Array Community → Array Community
  | .has c, acc => if acc.contains c then acc else acc.push c
  | .and a b, acc | .or a b, acc => b.asked (a.asked acc)
  | .not a, acc => a.asked acc
  | .ite a b c, acc => c.asked (b.asked (a.asked acc))
  | .tt, acc | .ff, acc => acc

/-- The communities that the tests of a residual program ask for. -/
def Tree.asked {α : Type} : Tree α → Array Community → Array Community
  | .ite (.comm _ _ t) a b, acc => b.asked (a.asked (t.asked acc))
  | .ite _ a b, acc => b.asked (a.asked acc)
  | .act _ k, acc => k.asked acc
  | _, acc => acc

/-- A link's residual with its identifiers renamed: the positions `LinkRes.ids` reads. -/
def LinkRes.rename (f : Nat → Nat) (g : Ip → Ip) (h : Community → Community) (L : LinkRes) : LinkRes :=
  { pre := { L.pre with
      remoteAs := f L.pre.remoteAs, remoteIp := g L.pre.remoteIp
      remoteRouterId := g L.pre.remoteRouterId, localRouterId := g L.pre.localRouterId
      receiverIds := L.pre.receiverIds.map f, clusterId := L.pre.clusterId.map f }
    main := { L.main with routerId := g L.main.routerId, localIp := g L.main.localIp }
    exp := L.exp.rename f g h
    post := { L.post with localAs := f L.post.localAs, localIp := g L.post.localIp }
    imp := { L.imp with localAs := f L.imp.localAs, remoteIp := g L.imp.remoteIp }
    impPolicy := L.impPolicy.map (·.rename f g h) }

/-- A link's residual with each identifier replaced by its index in `ρ`: equal for two links
exactly when their residuals differ only in their identifiers, used consistently. The communities in
`marks`, which some policy asks for, stand for themselves. -/
def LinkRes.skeleton (L : LinkRes) (ρ : Ids) (marks : Array Community := #[]) : LinkRes :=
  L.rename (fun n => (ρ.nats.idxOf? n).getD n)
    (fun i => match ρ.ips.idxOf? i with
      | some j => ⟨j.toUInt32⟩
      | none => i)
    (fun c => if marks.contains c then c else match ρ.comms.idxOf? c with
      | some j => .extended 0 0 j
      | none => c)

/-! ## Tables of links -/

/-- A link of a table: the session of router `receiver` with router `sender`, seen from the
receiver; whether the condition is about a route of the sender's BGP RIB (`link`), a main-RIB route it
exports directly (`mainRib`: `transferMain`), or a route announced by a neighbor outside the
network, which only the receiver's import transforms (`external`: `Bgp.importRoute`; `sender` is not
used then, and may be the receiver), or the sender's export alone (`export`: `Bgp.exportRoute`); and a
label, which decides what is asked of the link. -/
structure LinkSpec (κ : Type) where
  sender : Nat
  receiver : Nat
  session : Bgp.Session
  hop : Hop := .link
  label : κ

/-- The links of a network with what is asked of each: for a route `r` of the sender that
satisfies `Pre` of the link's label (and has network `net`, if given), the transfer over the link
satisfies `Post` of the label and the address the receiver hears the sender from, and fails only
with `Err`. -/
structure LinkTable (κ : Type) where
  net : Option Prefix
  cfg : Nat → Configuration
  links : List (LinkSpec κ)
  Pre : κ → Route → Prop
  /-- What more is known of the route, given the address the receiver hears the sender from: for an
  external hop, that this address is the announcement's next hop. -/
  PreAt : κ → Ip → Route → Prop := fun _ _ _ => True
  Post : κ → Ip → Option Route → Prop
  Err : κ → String → Prop

/-- The `u`-th configuration of a snapshot: the usual `cfg` of a table, for a network whose
routers are the snapshot's configurations in order. (A function of its own, not inlined, so that
compiled code that uses it refers to this library by a function.) -/
@[noinline] def configAt (s : Snapshot) (u : Nat) : Configuration := s.configs[u]!

theorem configAt_eq (s : Snapshot) (u : Nat) : configAt s u = s.configs[u]! := rfl

/-- The transfer a link's condition is about. -/
def xfer : Hop → Configuration → Configuration → Bgp.Session → Route → EvalM (Option Route)
  | .link => LeanBatfish.Smt.transfer
  | .mainRib => LeanBatfish.Smt.transferMain
  | .external => fun _ cv s r => Bgp.importRoute cv s r
  | .export => fun cu _ s r => Bgp.exportRoute cu s.reverse r

/-- The verification condition of a link of the table. -/
def LinkTable.Vc {κ : Type} (t : LinkTable κ) (l : LinkSpec κ) : Prop :=
  ∀ r, (∀ p, t.net = some p → r.network = p) → t.Pre l.label r →
    t.PreAt l.label l.session.remoteIp r →
    Triple (xfer l.hop (t.cfg l.sender) (t.cfg l.receiver) l.session r) True
      (t.Post l.label l.session.remoteIp) (t.Err l.label)

/-! ## Classes -/

/-- A class of links: the residual of its links as a function of their identifiers, and the
condition on the identifiers under which the class's verification condition is proved. -/
structure LinkClass (κ : Type) where
  label : κ
  hop : Hop
  T : Ids → LinkRes
  side : Ids → Bool

/-- The verification condition of a class: that of its residual, for all identifiers that
satisfy `side`. -/
def LinkClass.Ok {κ : Type} (t : LinkTable κ) (c : LinkClass κ) : Prop :=
  ∀ ρ, c.side ρ = true → ∀ r, (∀ p, t.net = some p → r.network = p) → t.Pre c.label r →
    t.PreAt c.label (c.T ρ).imp.remoteIp r →
    LinkRes.vcOf c.hop (c.T ρ) r (t.Post c.label (c.T ρ).imp.remoteIp) (t.Err c.label)

/-- The verification conditions of a list of classes. -/
def ClassesOk {κ : Type} (t : LinkTable κ) : List (LinkClass κ) → Prop
  | [] => True
  | c :: cs => c.Ok t ∧ ClassesOk t cs

theorem ClassesOk.mem {κ : Type} {t : LinkTable κ} : ∀ {cs : List (LinkClass κ)},
    ClassesOk t cs → ∀ c ∈ cs, c.Ok t
  | [], _, _, h => by cases h
  | _ :: _, ⟨h, hs⟩, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h
    · exact ClassesOk.mem hs c hc

/-- Whether a link is an instance of one of the classes: one with its label, whose residual at
the link's identifiers is the link's, and whose condition the identifiers satisfy. -/
def LinkTable.covers {κ : Type} [DecidableEq κ] (t : LinkTable κ) (cs : List (LinkClass κ))
    (l : LinkSpec κ) : Bool :=
  let L := resolveHop l.hop t.net (t.cfg l.sender) (t.cfg l.receiver) l.session
  let ρ := L.ids
  cs.any fun c => decide (c.label = l.label) && decide (c.hop = l.hop) && decide (c.T ρ = L) && c.side ρ

/-- Whether every link of the table is an instance of one of the classes. -/
def LinkTable.covered {κ : Type} [DecidableEq κ] (t : LinkTable κ) (cs : List (LinkClass κ)) :
    Bool :=
  t.links.all (t.covers cs)

/-- **The links of a table from its classes**: when every class's verification condition holds
and every link is an instance of a class (checked by computation), every link's verification
condition holds. -/
theorem LinkTable.vc_of_classes {κ : Type} [DecidableEq κ] (t : LinkTable κ)
    (cs : List (LinkClass κ)) (hcs : ClassesOk t cs) (h : t.covered cs = true) :
    ∀ l ∈ t.links, t.Vc l := by
  intro l hl r hn hpre hat
  have hcov := List.all_eq_true.mp h l hl
  simp only [LinkTable.covers, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcov
  obtain ⟨c, hc, ⟨⟨hlabel, hhop⟩, hT⟩, hside⟩ := hcov
  have hip : (resolveHop l.hop t.net (t.cfg l.sender) (t.cfg l.receiver) l.session).imp.remoteIp =
      l.session.remoteIp := by cases l.hop <;> rfl
  have hok := ClassesOk.mem hcs c hc _ hside r hn (hlabel ▸ hpre)
  rw [hT, hlabel, hhop, hip] at hok
  have hok := hok hat
  cases hm : l.hop with
  | link =>
    rw [hm] at hok
    exact link_triple rfl hn hok
  | mainRib =>
    rw [hm] at hok
    exact main_triple rfl hn hok
  | external =>
    rw [hm] at hok
    exact triple_of_match (import_sound t.net (t.cfg l.receiver) (t.cfg l.receiver) l.session r _ _ hn
      hok)
  | «export» =>
    rw [hm] at hok
    exact triple_of_match (export_sound t.net (t.cfg l.sender) (t.cfg l.receiver) l.session r _ _ hn hok)

end LeanBatfish.Staged
