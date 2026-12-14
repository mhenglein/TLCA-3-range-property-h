# TLCA 3 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/5c73bd68aa9406c9570040c1f1b842f4d2f98b2f) · [Coordination issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/67ceb666678fa8acdb5762de8fd0cd97b39f6014)

Main now includes work through `c664b698adeda0d9aa752e28f0197635ba7c36b5` and supersedes the earlier snapshot for that work. This draft uses source revision `c664b698adeda0d9aa752e28f0197635ba7c36b5` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

Use §§6.10–6.11 of paper/FinitePatterns.tex. A surviving path is necessary but can be long even in a positive example. Check whether paired developments can remove all paths while preserving both comparisons.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `extension/Captured.lean`
- `extension/CompleteRuns.lean`
- `extension/RunLoss.lean`
- `extension/WeakSteps.lean`
