# TLCA 3 · Research checkpoint

15 December 2026 · [Main](https://github.com/mhenglein/TLCA-3-range-property-h/tree/1234cf99eebaafcf5d0004d7bc5212c6ca2350f4) · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Previous archive](https://github.com/mhenglein/TLCA-3-range-property-h/tree/b46e291ba89d8749a3a1938f865a9b31c2d0cf63)

This draft starts from the publication superseding the older snapshot. The [two-event lemmas](extension/TwoEventBody.lean) expose the origin of the second call and retain an intermediate under two substitutions. The combined replay matched 1,755 exact axiom sets. Both ordinary and fresh kernel checks passed on 235 inputs. Regenerate the prefix with `python3 scripts/verify_orders.py`, then run `python3 checks/TwoEvent.py`. Mathematical review remains pending.

## Next check

Compare both possible origins of the last input under the refined interval. The general implication from mutual comparison to equality remains open.

Research checkout through `c858b8d67e87240e4d572f0820172219660ef4c2`. Recheck ownership before resuming.
