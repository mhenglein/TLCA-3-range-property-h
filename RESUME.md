# Locate growth on both exposed argument paths

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Source](TwoEvent.md)

Main reference [1234cf9](https://github.com/mhenglein/TLCA-3-range-property-h/commit/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) at `1234cf99eebaafcf5d0004d7bc5212c6ca2350f4`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/5372e322157f28648e7b13f966ce23ef7a11149b) with research through `189d1ba53947988d7abcecd528c3645945c90874`.

The two-event supplement records a one-sided reduction test and a necessary growth condition on each exposed path. The verified prefix plus supplement matched 1,956 exact axiom sets on 249 inputs and passed both kernel replays. The full antisymmetry question is open.

## Next test

Test whether both paths can realize the required leaf growth in one minimum counterexample. Rebuild the Orders prefix with python3 scripts/verify_orders.py before running python3 checks/TwoEvent.py.

Keep this resumption note off main and review further results separately.
