# Check signed counts along a given pair of reductions

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Source](TwoEvent.md)

Main reference [1234cf9](https://github.com/mhenglein/TLCA-3-range-property-h/commit/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) at `1234cf99eebaafcf5d0004d7bc5212c6ca2350f4`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/6e231cf706400247d45a2e68236ac3dccd0ec28f) with research through `c4cd52619175c1ed461f1a9f010979480cd4dadb`.

The signed test gives a sufficient condition for equality without bounding reduction length. Sharing a single identity term can obstruct the first shift even on identical outputs. The verified prefix and supplement passed 2,122 exact axiom comparisons and both kernel replays on 272 inputs. Two-event antisymmetry remains open.

## Next test

Test the copies which become identical after applying the supplied identity, including substitutions under binders. Rebuild the prefix with python3 scripts/verify_orders.py before python3 checks/TwoEvent.py.

Keep this resumption note off main and review further results separately.
