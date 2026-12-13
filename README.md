# TLCA 3. The range property for ℋ

**Andrew Polonsky already solved this problem.** [TLCA Problem 3](https://tlca.di.unito.it/opltlca/opltlcasu10.html) asks whether a closed lambda term on all closed inputs must be constant or have infinitely many values. Equality is in ℋ, the least lambda theory equating all unsolvable terms. Polonsky proved that **every positive finite size occurs**. This project verifies his result in Lean 4. See [his thesis, §6.5](https://www.skolemmachines.org/related/a.pdf#page=109) and [his 2012 paper](https://doi.org/10.2178/jsl.7704080).

**Must every finite range have binary meets? No.** The [working paper, pages 10–11](paper/FinitePatterns.pdf#page=10) gives a [Lean-checked seven-value counterexample](extension/NoMeets.lean). A meet must be the greatest common lower bound **among the outputs**. We compare ℋ-classes using the least preorder compatible with application and abstraction that contains ℋ and `Ω ≼ T` for every term.

The seven labels are ordered bit by bit with `0 < 1`.

```text
0000  1000  0100  1010  0101  1110  1101
```

The common lower bounds of `1110` and `1101` are `0000`, `1000` and `0100`. The last two are incomparable. A meet would have to be `1100`, which never occurs. The same example gives a pair with upper bounds and no join.

Every range of [at most four values has all binary meets](extension/MeetBound.lean). We have not settled sizes five and six. The order here is antisymmetric. We have no general proof of antisymmetry on finite ranges and make no priority claim.

## How the examples fit together

| Construction | Result |
| --- | --- |
| [Fixed rows](extension/OrderedRanges.lean) with tests `Ξ (X Rᵢ)` | Exactly the finite nonempty lattices as the rows vary. Equal argument counts guarantee a greatest output even with different classifiers taking their two distinct values at `I` and `Ω`. |
| [Two tests](paper/FinitePatterns.pdf#page=7) with a [modified classifier](extension/Spaced.lean) | `⟨P X, P (X Ω)⟩` gives `00`, `10`, `01` on `Ω`, `I`, `λu.I`. All meets exist. The last two values have [no common upper bound](extension/NoLattice.lean). Three is minimal for that failure. |
| [Four tests](extension/MeetExample.lean) using the same classifier | Two tests feed partial applications back to the input. The [shift argument](extension/MeetShift.lean) excludes `1100` for every closed input. |

## Read the papers

| Reading copy | Editable source | Lean proof |
| --- | --- | --- |
| [Verifying Polonsky’s counterexample (PDF)](paper/TLCA3.pdf) | [LaTeX](paper/TLCA3.tex) | [Standalone verification](output/TLCA3.lean) |
| [Finite ranges in ℋ can lack binary meets and joins (PDF)](paper/FinitePatterns.pdf) | [LaTeX](paper/FinitePatterns.tex) | [Fixed rows](extension/OrderedRanges.lean), [no join](extension/NoLattice.lean), [no meet](extension/NoMeets.lean) |

## Reproduce

Use [Lean 4.33.1](lean-toolchain) and Python 3.9 or later. No external Lean packages are required. Run from the repository root.

```sh
python3 scripts/verify_meets.py
python3 scripts/build_papers.py
```

The [proof checker](scripts/verify_meets.py) combines all proofs, checks the [expanded statements](checks/Meets.lean) and 101 exact axiom sets, then runs ordinary and fresh kernel replay. It writes the standalone source to `.work/Meets.lean`. See the [receipt](output/meets.json). The [paper builder](scripts/build_papers.py) needs Tectonic 0.17.0. Add `--only-cached` for a populated offline cache.

Earlier checks remain available for [Polonsky’s result](output/verified.json) (`scripts/verify.py`), [fixed rows](output/patterns.json) (`scripts/verify_patterns.py`) and the [three-value example](output/counterexample.json) (`scripts/verify_counterexample.py`).

[Program notes](Proof.md) · [Sources and prior work](Sources.md) · [Review and limits](Review.md) · [Publication checklist](PUBLICATION.md)
