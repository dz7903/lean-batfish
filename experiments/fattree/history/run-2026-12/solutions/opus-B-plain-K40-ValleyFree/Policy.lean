import LeanBatfishLib
set_option linter.unusedSimpArgs false

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The peer export policy Batfish generates for a Cisco neighbor without a route map. -/
def stdExport (name cn : String) : RoutingPolicy :=
  ⟨name, #[.ifThen (.call cn) #[.static .exitAccept] #[.static .exitReject]]⟩

theorem process_stdExport (ctx : Context) (name cn cname : String) (r : Route)
    (hfind : ctx.config.routingPolicies.find? cn = some ⟨cname, #[.static .returnTrue]⟩) :
    process ctx (stdExport name cn) r = .ok ⟨true, r⟩ := by
  unfold process stdExport
  rw [show policyFuel = 255 + 1 from rfl, callPolicy]
  simp only [List.forIn_cons, List.forIn_nil, Array.forIn_toList, ← Array.forIn_toList, List.toArray]
  rw [show (255 : Nat) = 254 + 1 from rfl, exec]
  rw [show (254 : Nat) = 253 + 1 from rfl, eval]
  simp only [lookupPolicy]
  simp [ReaderT.run, read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read, ReaderT.bind, bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hfind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, ReaderT.instMonadLift, StateT.run, StateT.bind, StateT.pure, StateT.modifyGet, StateT.get]
  rfl

end FatTree.PlainProof

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The policy named `name` of `c` is a standard peer export policy. -/
def stdExportB (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | some pol =>
    match pol.statements.toList with
    | [.ifThen (.call cn) ts fs] =>
      match ts.toList, fs.toList with
      | [.static .exitAccept], [.static .exitReject] =>
        match c.routingPolicies.find? cn with
        | some q =>
          match q.statements.toList with
          | [.static .returnTrue] => true
          | _ => false
        | none => false
      | _, _ => false
    | _ => false
  | none => false

theorem arr_eq {α : Type} {a : Array α} {l : List α} (h : a.toList = l) : a = l.toArray := by
  cases a; simp_all

theorem stdExportB_spec {c : Configuration} {name : String} (h : stdExportB c name = true) :
    ∃ pname cn cname, c.routingPolicies.find? name = some (stdExport pname cn) ∧
      c.routingPolicies.find? cn = some ⟨cname, #[.static .returnTrue]⟩ := by
  unfold stdExportB at h
  split at h
  · rename_i pol hf
    split at h
    · rename_i cn ts fs hst
      split at h
      · rename_i hts hfs
        split at h
        · rename_i q hq
          split at h
          · rename_i hqs
            refine ⟨pol.name, cn, q.name, ?_, ?_⟩
            · rw [hf]; cases pol; simp only at hst
              rw [arr_eq hst, arr_eq hts, arr_eq hfs]; rfl
            · rw [hq]; cases q; simp only at hqs; rw [arr_eq hqs]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h


theorem exportRoute_std {c : Configuration} {s : Bgp.Session} {x : Route}
    (h : stdExportB c s.localEnd.af.exportPolicy = true) :
    Bgp.exportRoute c s x = .ok ((Bgp.preExport s x).map (Bgp.postExport s x.nextHopIp?)) := by
  obtain ⟨pname, cn, cname, hf, hc⟩ := stdExportB_spec h
  unfold Bgp.exportRoute
  cases hp : Bgp.preExport s x with
  | none => rfl
  | some pre =>
    simp only [hf, Option.map_some]
    rw [process_stdExport _ pname cn cname pre hc]
    rfl

end FatTree.PlainProof
