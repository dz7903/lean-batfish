import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.runs.trial.Absint
import experiments.fattree.runs.trial.Know
import experiments.fattree.runs.trial.Pfx
import LeanBatfishLib.CBGraph.Bgp

/-!
# The network with 4 regions, by computation

Tiers, the ASes above each router, and the abstract evaluation of every link for every class of
paths `t`, of destinations `d` and service `s`: which links keep the interface (`linkFits`) and which
deliver every route of it (`linkDeliv`).
-/

namespace Trial.K4

open LeanBatfish LeanBatfish.Model Company

abbrev N : Network := Company.Policies.K4.network

def cfgOf (j : Nat) : Configuration := (N.routers[j]?.map (·.config)).getD default

theorem cfgOf_eq {j : Nat} (h : j < N.size) : cfgOf j = N.routers[j].config := by
  simp [cfgOf, Array.getElem?_eq_getElem h]

def tierOf (j : Nat) : Nat := (tier (cfgOf j).hostname).getD 9

/-- What the interface of a router says of the key communities. -/
def commK (down : Bool) (s : Nat) (c : Community) : Option Bool :=
  if c == downTag then some down
  else if c == externalTag then some true
  else if c == serviceTag 1 then some (s == 1)
  else if c == serviceTag 2 then some (s == 2)
  else if c == serviceTag 3 then some (s == 3)
  else if c == Bgp.noExport then some false
  else if c == Bgp.noAdvertise then some false
  else none

/-- What is known of an announcement from the WAN. -/
def commW (s : Nat) (c : Community) : Option Bool :=
  if c == externalTag then some false else commK false s c

def keyComms : List Community :=
  [downTag, externalTag, serviceTag 1, serviceTag 2, serviceTag 3, Bgp.noExport, Bgp.noAdvertise]

def addedKnow (K : Community → Option Bool) (a : Added) (c : Community) : Option Bool :=
  match a with
  | none => K c
  | some L => if L.contains c then some true else K c

def restrict (K : Community → Option Bool) (c : Community) : Option Bool :=
  if keyComms.contains c then K c else none

def fitsK (down : Bool) (s : Nat) (K : Community → Option Bool) : Bool :=
  keyComms.all fun c => K c == commK down s c

def aspK (wan : Bool) (t : Nat) (c : Configuration) (n : String) : Option Bool :=
  match c.asPathAccessLists.find? n with
  | none => none
  | some l =>
    if isKnownList l t then some true
    else if t != 2 && isHub l then some false else permitsKnow (know wan t) l.lines.toList

def acall (V : Val) (c : Configuration) (p : RoutingPolicy) : Option (List Out) :=
  seqCall (aexec V c 255) p.statements.toList

def valOf (wan : Bool) (t d : Nat) (c : Configuration) (K : Community → Option Bool) : Val :=
  ⟨plVal c d, aspK wan t c, K⟩

/-- The import stage of a route that the sender exported with what `K1` says of its communities. -/
def importOuts (t d : Nat) (cv : Configuration) (s : Bgp.Session) (K1 : Community → Option Bool) :
    Option (List Out) :=
  match s.localEnd.af.importPolicy.bind cv.routingPolicies.find? with
  | none => none
  | some ip => acall (valOf false t d cv K1) cv ip

def exportOuts (t d s0 : Nat) (j : Nat) (s : Bgp.Session) : Option (List Out) :=
  match (cfgOf j).routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
  | none => none
  | some pol => acall (valOf false t d (cfgOf j) (commK (decide (tierOf j < 3)) s0)) (cfgOf j) pol

def linkFits (t d s0 : Nat) (i : Nat) (l : BgpLink) : Bool :=
  match exportOuts t d s0 l.sender l.session with
  | none => false
  | some outs => outs.all fun (r1, a1) => !r1.value ||
    match importOuts t d (cfgOf i) l.session (restrict (addedKnow (commK (decide (tierOf l.sender < 3)) s0) a1)) with
    | none => false
    | some outs2 => outs2.all fun (r2, a2) => !r2.value ||
      (decide (tierOf i < tierOf l.sender) &&
        fitsK (decide (tierOf i < 3)) s0 (addedKnow (restrict (addedKnow (commK (decide (tierOf l.sender < 3)) s0) a1)) a2))

def linkDeliv (t d s0 : Nat) (i : Nat) (l : BgpLink) : Bool :=
  match exportOuts t d s0 l.sender l.session with
  | none => false
  | some outs => outs.all fun (r1, a1) => r1.value &&
    match importOuts t d (cfgOf i) l.session (restrict (addedKnow (commK (decide (tierOf l.sender < 3)) s0) a1)) with
    | none => false
    | some outs2 => outs2.all fun (r2, _) => r2.value

/-- The ASes of the senders of links whose sender is in a higher tier than `i`. -/
def aboveL (i : Nat) : List Nat :=
  (List.finRange N.size).flatMap fun k => N.routers[k].bgpLinks.toList.filterMap fun l =>
    if tierOf i < tierOf l.sender then some l.session.remoteAs else none

def loopOk (i : Nat) (l : BgpLink) : Bool :=
  !(aboveL l.sender).contains l.session.localAs && l.session.localAs != l.session.remoteAs &&
    decide (4200000000 ≤ l.session.localAs) && decide (tierOf i < tierOf l.sender)

def edgeB (t d s0 : Nat) (i : Fin N.size) (l : BgpLink) : Bool := linkDeliv t d s0 i l && loopOk i l

def rootB (i : Fin N.size) : Bool := tierOf i == 3

def branchB (i : Fin N.size) : Bool := tierOf i == 0

/-- What a gateway imports from the WAN. -/
def wanOk (t d s0 : Nat) (i : Nat) (sess : Bgp.Session) : Bool :=
  match sess.localEnd.af.importPolicy.bind (cfgOf i).routingPolicies.find? with
  | none => false
  | some ip =>
    match acall (valOf true t d (cfgOf i) (commW s0)) (cfgOf i) ip with
    | none => false
    | some outs => outs.all fun (r, a) => r.value && fitsK false s0 (addedKnow (commW s0) a)

def range1 (n : Nat) : List Nat := (List.range n).map (· + 1)

def allChecks : Bool :=
  (range1 4).all fun t => (range1 4).all fun d => (range1 3).all fun s0 =>
    ((List.finRange N.size).all fun i => N.routers[i].bgpLinks.all fun l => linkFits t d s0 i l) &&
    ((List.finRange N.size).all fun i => N.routers[i].externalPeers.all fun e => rootB i && wanOk t d s0 i e.2) &&
    N.reaches rootB (edgeB t d s0) 6 branchB

end Trial.K4

namespace Trial.K4

open LeanBatfish LeanBatfish.Model Company

def sessOk (l : BgpLink) : Bool :=
  l.session.isEbgp && l.session.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
  l.session.remoteEnd.af.capabilities.sendCommunity &&
  (Rx.dg l.session.remoteAs)[0]? == some '4' && !Policy.useOutputAttributesFor (cfgOf l.sender)

def staticChecks : Bool :=
  N.plainBgp && N.baseIn ownBlocks &&
  ((List.finRange N.size).all fun i => !Policy.useOutputAttributesFor (cfgOf i) &&
    N.routers[i].bgpLinks.all sessOk &&
    (aboveL i).all (fun a => (Rx.dg a)[0]? == some '4') &&
    N.routers[i].externalPeers.all fun e => e.2.isEbgp && decide (4200000000 ≤ e.2.localAs))

theorem staticChecks_ok : staticChecks = true := by native_decide

theorem allChecks_ok : allChecks = true := by native_decide

theorem mem_aboveL {i k : Nat} {l : BgpLink} (hk : k < N.size) (hl : l ∈ N.routers[k].bgpLinks)
    (ht : tierOf i < tierOf l.sender) : l.session.remoteAs ∈ aboveL i := by
  simp only [aboveL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  exact ⟨⟨k, hk⟩, l, Array.mem_toList_iff.mpr hl, by simp [ht]⟩

theorem aboveL_mono {i j a : Nat} (h : tierOf i < tierOf j) (ha : a ∈ aboveL j) : a ∈ aboveL i := by
  simp only [aboveL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at ha ⊢
  obtain ⟨k, l, hl, he⟩ := ha
  split at he
  · rename_i hlt; exact ⟨k, l, hl, by simp [show tierOf i < tierOf l.sender by omega]; simpa using he⟩
  · cases he

end Trial.K4
