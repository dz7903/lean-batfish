import experiments.fattree.runs.trial.Iface

/-!
# The verification conditions of the BGP links

Every BGP link of the network, with a label: the roles of its two routers and whether the
condition is about a main-RIB route the sender exports directly. A link keeps the routes it
carries within the receiver's interface; a link along which the destination spreads
(`deliverB`) also delivers a route, with the sender's address as next hop.
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def roleAt (u : Nat) : Role := roleOf (network.routers[u]!).config.hostname

abbrev Label := Role × Role × Bool

/-- The links along which the destination spreads. -/
def deliverB : Label → Bool
  | (.e00, .a0, false) | (.a0, .c, false) | (.c, .a, false) | (.a0, .e0, false)
  | (.a, .e, false) => true
  | _ => false

def spec (s r : Nat) (ses : Bgp.Session) (m : Bool) : LinkSpec Label :=
  ⟨s, r, ses, m, (roleAt s, roleAt r, m)⟩

def linksOf (r : Router) : List (LinkSpec Label) :=
  r.bgpLinks.toList.flatMap fun l =>
    spec l.sender r.index l.session false ::
    (if roleAt l.sender == .e00 then [spec l.sender r.index l.session true] else [])

def mkLinks : List (LinkSpec Label) := network.routers.toList.flatMap linksOf

/-- What a link is asked of the routes of the sender's interface. -/
def PreOf : Label → Route → Prop
  | (.e00, _, false), r => r.generated = false ∧ IfB r
  | (.e00, _, true), r => r.generated = false ∧ r.bgp = none
  | (s, _, _), r => Iface s r

def PostOf (lab : Label) (ip : Ip) (o : Option Route) : Prop :=
  if deliverB lab then ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = FatTree.dst ∧ Recv lab.2.1 z
  else ∀ z, o = some z → Recv lab.2.1 z

def ErrOf (lab : Label) (_ : String) : Prop := deliverB lab = false

def table : LinkTable Label where
  net := some FatTree.dst
  cfg u := (network.routers[u]!).config
  links := mkLinks
  Pre := PreOf
  Post := PostOf
  Err := ErrOf

set_option maxHeartbeats 0 in
set_option crush.timeout 200 in
set_option trace.smt.classes true in
link_classes tableOk : table unfolding [Iface, Recv, PreOf, PostOf, ErrOf, deliverB, IfB, IfR, IfRE, NoNx, down]

end FatTree.Guarded.K40.Sol
