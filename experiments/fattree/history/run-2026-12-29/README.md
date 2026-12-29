# The run of 2026-12-29

The 9 trials on unknown AS paths in fat trees (network `paths`; 4 and 20 pods). 6 accepted; the 4 accepted solutions of group C reviewed by hand, all compliant.

What happened, next to what was expected, is in `../../README.md`.

- `summary.md`: the table of the trials (`harness/summarize.py`); `main.log`: the queue's log.
- `reviews/<id>.md`: the hand reviews of B's and C's accepted solutions (A has no method to follow).
- `solutions/<id>/`: each agent's folder (`runs/<id>/`).
- `trials/<id>/`: `meta.json`, the grading logs, the prompt and the command.
- `transcripts.tar.xz`: the agents' transcripts, stderr and load logs.

Prefixes of the trials: `persist-` was told to use its whole budget (`FT_PERSIST=1`), `normal-` and `normal2-` were not, nor were
the trials with `run2-` or no prefix; `v2-` and `v3-` name later versions of group C's library.

The machine's home directory is written `~` in these copies.
