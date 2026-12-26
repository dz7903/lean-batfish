import experiments.fattree.runs.trial.Policy

/-!
# Recognizing the fragment in a configuration

`rmBody` reads a route map of the fragment from a configuration, `wrapperBody` a peer export
policy that calls the common export policy and a route map. Both are checked by computation
on the network; their soundness lemmas give the statements the interpreter runs.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Policy

def parseSetOp : Statement → Option SetOp
  | .setLocalPreference (.literal v) => some (.lp v)
  | .setMetric (.literal v) => some (.metric v)
  | .setCommunities (.union ⟨[.input, .literal L]⟩) => some (.comm L)
  | _ => none

theorem parseSetOp_eq {st : Statement} {op : SetOp} (h : parseSetOp st = some op) :
    op.toStmt = st := by
  unfold parseSetOp at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def parseLast : Statement → Option Bool
  | .static .returnTrue => some true
  | .static .returnFalse => some false
  | _ => none

theorem parseLast_eq {st : Statement} {acc : Bool} (h : parseLast st = some acc) :
    Statement.static (if acc then .returnTrue else .returnFalse) = st := by
  unfold parseLast at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def parseFinal : List Statement → Option (List SetOp × Bool)
  | [] => none
  | [st] => (parseLast st).map fun acc => ([], acc)
  | st :: st' :: rest => (parseSetOp st).bind fun op =>
      (parseFinal (st' :: rest)).map fun (ops, acc) => (op :: ops, acc)

theorem parseFinal_eq : ∀ {l : List Statement} {ops : List SetOp} {acc : Bool},
    parseFinal l = some (ops, acc) →
    (ops.map SetOp.toStmt) ++ [Statement.static (if acc then .returnTrue else .returnFalse)] = l
  | [], _, _, h => by simp [parseFinal] at h
  | [st], ops, acc, h => by
    simp only [parseFinal, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨a, ha, rfl, rfl⟩ := h
    simp [parseLast_eq ha]
  | st :: st' :: rest, ops, acc, h => by
    simp only [parseFinal, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨op, hop, ⟨ops', acc'⟩, hrest, rfl, rfl⟩ := h
    rw [List.map_cons, List.cons_append, parseSetOp_eq hop, parseFinal_eq hrest]

def parseGuard : BooleanExpr → Option Guard
  | .matchCommunities .input (.reference name) => some (.comm name)
  | .matchPrefixSet (.named name) => some (.pfx name)
  | _ => none

theorem parseGuard_eq {e : BooleanExpr} {g : Guard} (h : parseGuard e = some g) : g.toExpr = e := by
  unfold parseGuard at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def parseBody : Nat → Statement → Option Body
  | 0, _ => none
  | _ + 1, .static .returnLocalDefaultAction => some .dflt
  | _ + 1, .traceable ⟨l⟩ => (parseFinal l).map fun (sets, acc) => .final sets acc
  | n + 1, .ifThen e ⟨[t]⟩ ⟨[f]⟩ => (parseGuard e).bind fun g => (parseBody n t).bind fun bt =>
      (parseBody n f).map fun bf => .ite g bt bf
  | _ + 1, _ => none

theorem parseBody_eq : ∀ {n : Nat} {st : Statement} {b : Body}, parseBody n st = some b → b.toStmt = st
  | 0, _, _, h => by simp [parseBody] at h
  | n + 1, st, b, h => by
    unfold parseBody at h
    split at h
    all_goals first
      | (simp only [Option.map_eq_some_iff] at h
         obtain ⟨⟨sets, acc⟩, hf, rfl⟩ := h
         simp only [Body.toStmt]
         rw [← parseFinal_eq hf]
         simp; done)
      | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
         obtain ⟨g, hg, bt, ht, bf, hf, rfl⟩ := h
         simp only [Body.toStmt, parseGuard_eq hg, parseBody_eq ht, parseBody_eq hf]; done)
      | (simp at h; done)
      | (cases h; done)
      | (cases h; rfl)

/-- The route map `name` of the configuration, in the fragment. -/
def rmBody (cfg : Configuration) (name : String) : Option Body :=
  match cfg.routingPolicies.find? name with
  | some ⟨_, ⟨[st]⟩⟩ => (parseBody 64 st).bind fun b => if b.depth ≤ 251 then some b else none
  | _ => none

theorem rmBody_eq {cfg : Configuration} {name : String} {b : Body} (h : rmBody cfg name = some b) :
    (∃ n, cfg.routingPolicies.find? name = some ⟨n, #[b.toStmt]⟩) ∧ b.depth ≤ 251 := by
  unfold rmBody at h
  split at h
  · rename_i n st hfind
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨b', hb', hd⟩ := h
    split at hd
    · simp only [Option.some.injEq] at hd; subst hd
      exact ⟨⟨n, by rw [hfind, parseBody_eq hb']⟩, by assumption⟩
    · cases hd
  · cases h

/-- The common export policy: it returns true. -/
def commonOk (cfg : Configuration) (name : String) : Option String :=
  match cfg.routingPolicies.find? name with
  | some ⟨n, ⟨[.static .returnTrue]⟩⟩ => some n
  | _ => none

theorem commonOk_eq {cfg : Configuration} {name n : String} (h : commonOk cfg name = some n) :
    cfg.routingPolicies.find? name = some ⟨n, #[.static .returnTrue]⟩ := by
  unfold commonOk at h
  split at h
  · rename_i n' hf; simp only [Option.some.injEq] at h; subst h; exact hf
  · cases h

/-- A peer export policy: the common export policy and a route map. -/
def wrapperBody (cfg : Configuration) (name : String) : Option Body :=
  match cfg.routingPolicies.find? name with
  | some ⟨_, ⟨[.ifThen (.conjunction ⟨[.call c, .call r]⟩) ⟨[.static .exitAccept]⟩
      ⟨[.static .exitReject]⟩]⟩⟩ => (commonOk cfg c).bind fun _ => rmBody cfg r
  | _ => none

theorem wrapperBody_eq {cfg : Configuration} {name : String} {b : Body}
    (h : wrapperBody cfg name = some b) :
    ∃ n c r cn rn, cfg.routingPolicies.find? name = some ⟨n, #[wrapperStmt c r]⟩ ∧
      cfg.routingPolicies.find? c = some ⟨cn, #[.static .returnTrue]⟩ ∧
      cfg.routingPolicies.find? r = some ⟨rn, #[b.toStmt]⟩ ∧ b.depth ≤ 251 := by
  unfold wrapperBody at h
  split at h
  · rename_i n c r hfind
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨cn, hc, hr⟩ := h
    obtain ⟨⟨rn, hrn⟩, hd⟩ := rmBody_eq hr
    exact ⟨n, c, r, cn, rn, hfind, commonOk_eq hc, hrn, hd⟩
  · cases h

end FatTree.Exits.K20.Trial
