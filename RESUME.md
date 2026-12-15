# Use one list of live positions for all prices

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Source](TwoEvent.md)

Main reference [1234cf9](https://github.com/mhenglein/TLCA-3-range-property-h/commit/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) at `1234cf99eebaafcf5d0004d7bc5212c6ca2350f4`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/98ac8f10591645ee3efb6ace55da9b0db3187789) with research through `4c5de404e2202e47567b0fd718630ad56e295fb6`.

The draft derives strict concavity across the columns using a single finite list of positions for all admissible prices at a fixed row and pruning. The verified prefix and supplement matched 2,012 exact axiom sets on 257 inputs. Both kernel replays passed. There is no uniform bound on multiplicities or word lengths.

## Next test

Test which original histories can coincide in both time directions at a fixed fork. Rebuild the prefix with python3 scripts/verify_orders.py before running python3 checks/TwoEvent.py. Two-event antisymmetry remains open.

Keep this resumption note off main and review further results separately.
