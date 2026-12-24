# The run of 2026-12 (`plan.md`)

All 168 trials of `plan.md` (model claude-opus-5-5; groups A, B, C; policies plain, guarded,
open, irregular; 4, 12, 20 and 40 pods), run 2026-12-09 to 2026-12-23 on one server.
166 accepted; every accepted B and C solution reviewed by hand and compliant (110 reviews).
Not accepted: `opus-C-plain-K12-ValleyFree` (the grading build's solver call timed out in
`ParseStr.lean`; it had passed in the agent's container) and `opus-C-guarded-K40-ValleyFree`
(one `sorry` left when the agent stopped).

- `summary.md`: the table of all trials (`harness/summarize.py`).
- `reviews/<id>.md`: the hand reviews (`results/<id>/review.md`).
- `solutions/<id>/`: each agent's solution (`runs/<id>/`).
- `trials/<id>/`: `meta.json`, the grading log `check.log`, the prompt and the command.
- `transcripts.tar.xz`: the agents' transcripts, stderr and load logs, and `aborted/`: the
  trials set aside (killed with the launching session, or stopped by the account's usage limit
  or the weekly-usage stop) and run again.

The machine's home directory is written `~` in these copies.
