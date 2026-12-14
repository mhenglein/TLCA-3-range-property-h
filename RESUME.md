# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/5c73bd68aa9406c9570040c1f1b842f4d2f98b2f) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/8b4d91148fd1e9e99c8952dd1b6ad674a721a314)

Main includes the verified work through `c664b698adeda0d9aa752e28f0197635ba7c36b5` and supersedes the earlier draft for those results. This snapshot uses research revision `73b2acf69c25fb51787c73b145bd4b890b5c970d` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Use the recurrence example and the complete runs in extension/. Check the loss accounting for contextual contraction and the revised paper separately. The path criterion on main is necessary only. Mutual comparison versus equality remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `checks/Comparison.lean`
- `checks/comparison.txt`
- `extension/Captured.lean`
- `extension/CompleteRuns.lean`
- `extension/Recurring.lean`
- `extension/RunLoss.lean`
- `extension/WeakSteps.lean`
- `output/orders.json`
- `paper/FinitePatterns.pdf`
- `paper/FinitePatterns.tex`
- `paper/LaTeX.zip`
- `paper/references.bib`
- `scripts/verify_orders.py`
