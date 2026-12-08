# Earlier plans and results

The plans of the runs made before the experiment was moved to this branch, with their results,
as they were written. They use the earlier names:

| Here | Now |
| --- | --- |
| arm A, arm B (`plan.md`) | groups A and B |
| arm C (`plan-arm-c.md`): the SMT library, suggested in the prompt | dropped: its agents never used the solver |
| arm C′ (`plan-arm-c-prime.md`): the SMT library, the symbolic method required | group C's rules and prompt |
| arm C″ (`plan-arm-c-double-prime.md`): arm C′ on the library with staged VC generation | group C |

What changed since, besides the names:

- All groups now run on Lean v4.36.0 and one image definition (`harness/Dockerfile`); arms A
  and B ran on v4.35.0.
- The rules and scripts given to group C no longer say "arm C′". The prompt's text is arm
  C′'s, except that it also names what the library has gained since: the command
  `link_classes` and the selection conditions of `Smt/Selection`.
- The scripts named in these plans (`Dockerfile.c`, `build-cp.sh`, `launch-cpp.sh`,
  `selfcheck-cp.sh`, ...) are replaced by `harness/build-images.sh`, `harness/launch.sh` and
  `harness/selfcheck.sh`. The trials' transcripts and solutions (`results/`, `runs/`) stayed
  on the machine that ran them.
- The fat trees of these plans are those of the policy `guarded`, the only one then. Their
  snapshots, models and challenges moved from `spec/k<K>/` and `spec/Challenges/` to
  `spec/guarded/`, their names from `FatTree.K<k>` to `FatTree.Guarded.K<k>`, and the harness
  takes the policy as an argument (`check.sh <trial> <policy> <k> <Name>`).
