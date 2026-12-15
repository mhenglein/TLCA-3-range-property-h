# Test strict comparison on cycles of templates

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Source](TwoEvent.md)

Main reference [1234cf9](https://github.com/mhenglein/TLCA-3-range-property-h/commit/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) at `1234cf99eebaafcf5d0004d7bc5212c6ca2350f4`. Extends [the previous draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/c75c8018f2d04ffd42ba3dbf6c9a7b9ef2b024b7). Research tracked through `c484ea78b081d5ee03aba2960ffc3f63865fd893`.

The new arguments track live spines and labelled leaves. On a cycle of reduction, structural enlargement and free generalization the first two kinds of steps are two-sided structural matches. The check on the verified Orders prefix matched 1,849 exact axiom sets and both kernel replays passed.

## Next test

Check whether a strict two-event interval generates a cycle that uses only the allowed free generalizations. Rebuild the prefix with python3 scripts/verify_orders.py and run python3 checks/TwoEvent.py. Antisymmetry remains open.

Keep this resumption note off main. Use the current main revision when reviewing any further result.
