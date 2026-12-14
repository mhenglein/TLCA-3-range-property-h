# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/6749005b429a3f5bd103ac70cb376215e82e7399) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/f8fee4c8c28a50a243eec17b2dd9bf96e8ec645e)

Main includes the verified work through `25003a16004569cfb41b92f7e2fd3cc8d15221cf` and supersedes the earlier draft for those results. This snapshot uses research revision `25003a16004569cfb41b92f7e2fd3cc8d15221cf`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

The two-contraction criterion is on main. Check the new exposition against WrappedComparison and WrappedStages. Rebuild both papers and the source archive together, then verify their receipts. Antisymmetry is open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `paper/FinitePatterns.tex`
