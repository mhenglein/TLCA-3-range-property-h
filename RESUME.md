# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/6769f8a3c781994f1d23d776fd586324af8fe5e6) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/83437f7197b4a41840f8cb3f707d065bd138b16b)

Main includes the verified work through `28fae54cc052f6cfe538720486d609c9abf9cc1d` and supersedes the earlier draft for those results. This snapshot uses research revision `28fae54cc052f6cfe538720486d609c9abf9cc1d`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

For the nested runs on main, test whether the additional events can all be explained by identity padding and whether they can force a strict comparison. The general problem remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
