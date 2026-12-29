# The run of 2026-12-29

The 6 trials on unknown AS paths, destinations and services together (network `policies`, 4 regions). 4 accepted; the 3 accepted solutions of groups B and C reviewed by hand, all compliant. One trial of C (`normal-opus-C`) was cut off by the harness.

What happened, next to what was expected, is in `../../README.md`.

- `summary.md`: the table of the trials (`harness/summarize.py`); `main.log`: the queue's log.
- `reviews/<id>.md`: the hand reviews of B's and C's accepted solutions (A has no method to follow).
- `solutions/<id>/`: each agent's folder (`runs/<id>/`).
- `trials/<id>/`: `meta.json`, the grading logs, the prompt and the command.
- `transcripts.tar.xz`: the agents' transcripts, stderr and load logs.

Prefixes of the trials: `persist-` was told to use its whole budget (`FT_PERSIST=1`), `normal-` and `normal2-` were not, nor were
the trials with `run2-` or no prefix; `v2-` and `v3-` name later versions of group C's library.

The machine's home directory is written `~` in these copies.
