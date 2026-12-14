# Draft · TLCA 3 · Rank alignment in the range problem

14 Dec 2026, 13:28 UTC · [Coordination issue #1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Published results](https://github.com/mhenglein/TLCA-3-range-property-h/tree/main)

**Work in progress.** The last reviewed research commit is `ea214945bfcc217fe0d5dbb55bd41c9700dbe60e`. This snapshot uses `ea214945bfcc217fe0d5dbb55bd41c9700dbe60e` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Start with §6.10 of paper/FinitePatterns.tex and extension/EventAlignment.lean. Can changing the reverse certificate align ranks in the presence of unbounded runs? The bounded-run result alone does not give the unrestricted implication.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 scripts/verify_patterns.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

This checkpoint records the open problem and next test. The research files match the reviewed commit. There is no additional proof in this snapshot.
