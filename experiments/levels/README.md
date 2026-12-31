# Scaling experiment: tunnels between security levels

How agents prove one property as the network grows. `plan.md` has the question, the cells, the method
and the predictions; `report.md` the results, and `trials/` the solutions and transcripts.
The first part (36 trials) is about networks that have the property, the second (24 trials) about networks with a fault,
the third (15 trials) about networks with random connections; those of the first part are then called *trivial*.

- `generate.py` writes the configurations of a network and exports them with Batfish.
- `generate_random.py` does the same for the random networks; the table of the largest one is not in the repository, only its checksum.
- `spec/` is the networks: one folder per size, and `family/` for any size; `<size>-<fault>/` and `family-<fault>/` have a fault; `<size>r/` have random connections. An agent gets one of them.
- `reference/` is our own proofs, which test the grading, and `Validate.lean`; agents never see them.
- `harness/` builds the images, runs and grades the trials (adapted from the fat-tree experiment).

```sh
harness/build-images.sh                 # from the committed repository
harness/selfcheck.sh
export CLAUDE_CODE_OAUTH_TOKEN=...      # or ANTHROPIC_API_KEY
harness/run_all.py                      # results/<cell>-<repetition>/ and runs/<cell>-<repetition>/
```
