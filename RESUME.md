# Track opposite changes of class on one sequence of prunings

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Source](TwoEvent.md)

Main reference [1234cf9](https://github.com/mhenglein/TLCA-3-range-property-h/commit/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) at `1234cf99eebaafcf5d0004d7bc5212c6ca2350f4`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/eb6564b707293f837047aa073bf32726dae0e57f) with research through `2448c7e3dda1c6f0b9d737873f3abfc9cce649da`.

The Lean draft tracks two opposite changes of class along one nested sequence of prunings. Both distinguished positions escape every bounded argument depth. The isolated replay passed 2,181 exact axiom comparisons and both kernel replays on 280 inputs. The general two-event implication remains open.

## Next test

Use the return comparison on the same sequence in Track.switches. A change in a pruning need not survive on the full term. Rebuild the prefix with python3 scripts/verify_orders.py before python3 checks/TwoEvent.py.

Keep this resumption note off main and review further results separately.
