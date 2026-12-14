# TLCA 3 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-3-range-property-h/tree/0b869104cdfdd09c6fc54e662f29def601b4f9a4) · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/7d86c0a72d6fab0738a4aea88d2d1511de3878c5)

Main includes the verified work through `576495a1ef7d31e7fb10dc0cbbd60fef0130d40e` and supersedes the earlier draft for those results. This snapshot uses research revision `576495a1ef7d31e7fb10dc0cbbd60fef0130d40e`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Check whether the middle-call obstruction survives the added demand tests and reductions inside an argument. Rebuild the comparison statement, exact audit and paper. Antisymmetry remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 scripts/verify_patterns.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `checks/Comparison.lean`
- `checks/comparison.txt`
- `extension/BareReturn.lean`
- `extension/CallDemand.lean`
- `extension/DemandCalls.lean`
- `extension/DemandChildren.lean`
- `extension/DemandCriterion.lean`
- `extension/DemandExamples.lean`
- `extension/DemandPaths.lean`
- `extension/DemandRows.lean`
- `extension/DiscardDemand.lean`
- `extension/EtaRows.lean`
- `extension/EtaRowsLimit.lean`
- `extension/Focused.lean`
- `extension/GrowingDemand.lean`
- `extension/LastDemand.lean`
- `extension/MaskedRows.lean`
- `extension/NestedDemand.lean`
- `extension/ReturnHole.lean`
- `scripts/verify_orders.py`
