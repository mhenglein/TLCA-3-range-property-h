# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/fea5258002015d68d9327cf5281da308d043fc78) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/6479d598bc0395d0961ad19065b222a30c2e70f2)

Main includes the verified work through `74df37149562dc23e7f81cc8a044ac55bbc4a590` and supersedes the earlier draft for those results. This snapshot uses research revision `74df37149562dc23e7f81cc8a044ac55bbc4a590`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

The one-contraction proof on main leaves arbitrary returns after a deletion open. Test whether guarded copies of the initial redex can be followed through a longer reduction. Rebuild the combined Comparison file, regenerate the receipt and check the exact audit sets.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `checks/Comparison.lean`
- `checks/comparison.txt`
- `extension/Cofinal.lean`
- `extension/Depth.lean`
- `extension/Frames.lean`
- `extension/FreeRoot.lean`
- `extension/GuardedCopies.lean`
- `extension/Idle.lean`
- `extension/Offers.lean`
- `extension/Restricted.lean`
- `extension/Slide.lean`
- `scripts/verify_orders.py`
