# The run of 2026-12-25

The 4 trials of group C on unknown routes from outside, with the fixed library, run 2026-12-25 and 26.
1 accepted (reviewed, compliant). `lists-opus-C-exits-K20-ExternalRoute` was not accepted officially but passed an extra
check, and has a review too. The four reviews without `lists-` belong to the trials of the branch
`experiment-fattree-external-routes`, on which this branch is based.

What happened, next to what was expected, is in `../../README.md`.

- `summary.md`: the table of the trials (`harness/summarize.py`); `main.log`: the queue's log.
- `reviews/<id>.md`: the hand reviews of B's and C's solutions (A has no method to follow).
- `solutions/<id>/`: each agent's folder (`runs/<id>/`).
- `trials/<id>/`: `meta.json`, the grading logs, the prompt and the command.
- `transcripts.tar.xz`: the agents' transcripts, stderr and load logs.

The machine's home directory is written `~` in these copies.
