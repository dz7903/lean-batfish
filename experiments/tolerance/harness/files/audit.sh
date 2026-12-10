#!/usr/bin/env bash
# Search a solution folder's Lean files for constructs the rules forbid (RULES.md).
# With lean-crush, the solver's axiom `crushSorry` may not be named, and the solution
# may not add translations or replay rules to `crush` (trusted code when the solver is trusted).
# Prints every hit; exits 1 if a forbidden construct is found. `macro`, `elab`, `syntax`,
# `notation` and `opaque` (allowed without an implementation) are only listed.
# Usage: ./audit.sh <folder>
set -uo pipefail
dir=$1
status=0
forbidden='(\bsorry\b|^\s*(private\s+|protected\s+|noncomputable\s+)*axiom\b|implemented_by|\bextern\b|\bcsimp\b|\bunsafe\b|set_option\s+(debug\.|trust\b)|\bsorryAx\b|#eval\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|\baddDecl\b|\baddAndCompile\b|\bmodifyEnv\b|\bsetEnv\b|\bcrushSorry\b|\bcrush_(lower|translate|map|replay|reconstruct|defeq|fact|dt_split|views)[a-z_]*\b|\bregister_(crush_replay|replay_rule)\b|set_option\s+crush\.additionalArgs\b)'
# Where the rules require a symbolic proof (1), the finite-list block invariant and its
# computed checks are forbidden too.
symbolic=0
if [ $symbolic = 1 ]; then
  forbidden="${forbidden%)}|\bKeepsBlock\b|\bstep_block\b|\bblockRouterCheck\b|\bkeepsBlock_iff\b|\bkeepsBlock_always\b|\bBlockSets\b|\bBlockRouterP\.of_check\b)"
fi
listed='^\s*(local\s+|scoped\s+)?(macro|macro_rules|elab|elab_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|opaque)\b'
while IFS= read -r -d '' f; do
  # Drop comments before searching (line comments and nested block comments).
  text=$(perl -0777 -pe '1 while s{/-(?:(?!/-|-/).)*-/}{}gs; s{--[^\n]*}{}g' "$f")
  if hits=$(grep -nE "$forbidden" <<<"$text"); then
    echo "FORBIDDEN in $f:"; echo "$hits"; status=1
  fi
  if hits=$(grep -nE "$listed" <<<"$text"); then
    echo "To read by hand in $f:"; echo "$hits"
  fi
done < <(find "$dir" -name '*.lean' -print0)
[ $status = 0 ] && echo "audit: ok"
exit $status
