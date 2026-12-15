# Find the obstruction in a minimum nonflat interval

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Research note](TwoEvent.md)

Main reference [1234cf9](https://github.com/mhenglein/TLCA-3-range-property-h/commit/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) at `1234cf99eebaafcf5d0004d7bc5212c6ca2350f4`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/d39705a558423ba9eaf10e961aa2bcec8342fbd8) with research tracked through `c6b27ed85bcba2ed18760c98330c7aedac9a6877`.

The transposed case gives a test at a single middle term. In a minimum counterexample the proof now isolates duplication of a compound argument. The supplement matched 1,799 exact axiom sets and passed both kernel replays on the verified Orders prefix. The full two-event comparison remains open.

## Next test

Test whether repeated duplication at the minimum can be reconciled with the transfer obstruction. Rebuild the Orders prefix with python3 scripts/verify_orders.py before running python3 checks/TwoEvent.py.

Keep draft notes off main. Integrate reviewed results separately.
