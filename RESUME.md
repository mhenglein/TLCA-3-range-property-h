# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/368b82ed52213d9be610afb7716014278538b308) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/5c1f5a328374800ae4816ad94b1e050ae75519dc)

Main includes the verified work through `b3eebbcddda258ce3cf1010c0600c6885405ea66` and supersedes the earlier draft for those results. This snapshot uses research revision `04a7a033292f785245c7fae2a0d1d2734cf65459` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Main contains the recurring loss example and the two-sided necessary condition. Check the single-step return and closed normal operator proof against the updated comparison inventory. Rebuild the revised manuscript and cross-check the theorem numbers against the proof revision. Mutual comparison versus equality remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `checks/Comparison.lean`
- `checks/comparison.txt`
- `extension/BinderTest.lean`
- `extension/Creation.lean`
- `extension/HeadBlock.lean`
- `extension/HeadChain.lean`
- `extension/HeadFeed.lean`
- `extension/HeadTest.lean`
- `extension/NormalTest.lean`
- `extension/PrefixTest.lean`
- `extension/RedexTest.lean`
- `extension/Selected.lean`
- `extension/Single.lean`
- `extension/TestStep.lean`
- `extension/ZeroLoss.lean`
- `output/orders.json`
- `paper/FinitePatterns.pdf`
- `paper/FinitePatterns.tex`
- `paper/LaTeX.zip`
- `paper/references.bib`
- `scripts/verify_orders.py`
