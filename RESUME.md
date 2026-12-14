# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/5b946d85f22295c418eac5b019570e645505ad86) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/715bfb4242fafa2d565891badbd900ae47aa45da)

Main includes the verified work through `6c861c3e17e9df079550631dba20caf0e6c03b24` and supersedes the earlier draft for those results. This snapshot uses research revision `6c861c3e17e9df079550631dba20caf0e6c03b24`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

The comparison criterion and revised paper are on main. Test whether the unmatched stack at I can survive the two paths in Theorem 6.50. Antisymmetry remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
