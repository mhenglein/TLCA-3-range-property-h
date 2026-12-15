# Use the verified supplement on main for the return test

15 December 2026 · [Issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) · [Source](TwoEvent.md)

Main reference [33977d7](https://github.com/mhenglein/TLCA-3-range-property-h/commit/33977d775530ebe2fc81a2bfe0d222767fb44300) at `33977d775530ebe2fc81a2bfe0d222767fb44300`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-3-range-property-h/commit/9c593c48ebc27a0014b939585c71e7f298874720) with research through `2114fa9d15387d54f9a98022d48c87807e78ddee`.

The linked main revision supersedes this draft for the entire supplement through 2114fa9. Both kernel replays and 2,259 exact axiom checks passed on 297 inputs. In a strict comparison every join requires copying on both sides and a fixed threshold crossing on the lower side. The two-event equality question remains open.

## Next test

Track the two pruned copies from the first threshold gain through the return. Must the same copies witness lambda duplication? Rebuild the prefix with python3 scripts/verify_orders.py before python3 checks/TwoEvent.py.

Keep this resumption note off main and review further results separately.
