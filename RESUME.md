# TLCA 3 · Research checkpoint

14 December 2026 · [Research issue](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Earlier snapshot](https://github.com/mhenglein/TLCA-3-range-property-h/tree/b88fca23db82b93d2ee86d21cb8f5163fbf436e8)

[Main at capture](https://github.com/mhenglein/TLCA-3-range-property-h/tree/0ec1073d5b95e667eca00a0d40b51f59ae5131c2) is the published baseline and supersedes earlier drafts for results already there. Keep this file off main.

## Verification and limits

The published forwarding test and its receipt supersede the previous snapshot. The additional direct-lambda and selection files are provisional. The paper and proof can differ during this work.

This snapshot includes work through `f112b500a13f6ac93eae9382e2235ccf40557a49` with 30 additional selected working files. Integration checks covered file integrity and scope. The full provisional tree has not been certified.

## Next test

Check both time orders of the paired exclusion. Rebuild the source and verify fresh replay with scripts/verify_orders.py before using the expanded comparison. Antisymmetry remains unresolved.

Recheck ownership and the current default branch before resuming. Preserve later changes and keep source claims distinct from checked results.

## Files changed from the baseline

- `checks/Comparison.lean`
- `checks/comparison.txt`
- `extension/AlternatingRuns.lean`
- `extension/ArgumentRoute.lean`
- `extension/BodyArms.lean`
- `extension/BodyCut.lean`
- `extension/BodyRoute.lean`
- `extension/CentredShift.lean`
- `extension/DelayedCut.lean`
- `extension/DemandChildren.lean`
- `extension/DemandRows.lean`
- `extension/ForwardArgument.lean`
- `extension/InnerChain.lean`
- `extension/LastDemand.lean`
- `extension/LaterShift.lean`
- `extension/PaddedBound.lean`
- `extension/PaddedMasks.lean`
- `extension/PaddedPieces.lean`
- `extension/PaddedRows.lean`
- `extension/PaddedSelection.lean`
- `extension/PaddedTest.lean`
- `extension/RunWindow.lean`
- `extension/SentArgument.lean`
- `extension/SentCriterion.lean`
- `extension/SentEdge.lean`
- `extension/SentSelection.lean`
- `extension/SentTransfer.lean`
- `extension/VariableDescent.lean`
- `paper/FinitePatterns.tex`
- `scripts/verify_orders.py`
