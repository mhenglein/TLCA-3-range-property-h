# TLCA 3. The range property for ℋ

**Andrew Polonsky already solved this problem.** [TLCA Problem 3](https://tlca.di.unito.it/opltlca/opltlcasu10.html) asks whether a closed lambda term on all closed inputs must be constant or have infinitely many values. Equality is in ℋ, the least lambda theory equating all unsolvable terms. Polonsky proved that **every positive finite size occurs**. This project verifies his result in Lean 4. See [his thesis, §6.5](https://www.skolemmachines.org/related/a.pdf#page=109) and [his 2012 paper](https://doi.org/10.2178/jsl.7704080).

**Must a finite range form a lattice? No.** Our [working paper, pages 7–9](paper/FinitePatterns.pdf#page=7) gives a Lean-checked counterexample to this separate question. Use the least preorder compatible with application and abstraction that contains ℋ and `Ω ≼ T` for every term. Compare the ℋ-classes of outputs.

For a modified two-valued term `P`, label `P Ω` by 0 and `P I` by 1. The closed term `F = λx.⟨P x, P (x Ω)⟩` has exactly these values.

| Input | Output label |
| --- | --- |
| Ω | 00 |
| I | 10 |
| λu.I | 01 |

The two tests cannot both return 1. Thus `10` and `01` have **no common upper bound in the range**. Three is the smallest size for this obstruction. The range is partially ordered and has all binary meets.

Fixed single-argument tests `Ξ (X Rᵢ)` give precisely the finite nonempty lattices as the rows vary. If each classifier takes its two distinct values at I and Ω, equal argument counts guarantee a greatest output even when the classifiers differ. The counterexample uses zero arguments and one. We have no classification of all finite images. Priority for these extensions is unconfirmed.

## Read the papers

| Reading copy | Editable source | Lean proof |
| --- | --- | --- |
| [Verifying Polonsky’s counterexample (PDF)](paper/TLCA3.pdf) | [LaTeX](paper/TLCA3.tex) | [Standalone verification](output/TLCA3.lean) |
| [Finite patterns and a three-element range without a join (PDF)](paper/FinitePatterns.pdf) | [LaTeX](paper/FinitePatterns.tex) | [Fixed rows](extension/OrderedRanges.lean), [modified classifier](extension/Spaced.lean), [counterexample](extension/NoLattice.lean) |

## Reproduce

Use [Lean 4.33.1](lean-toolchain) and Python 3.9 or later. No external Lean packages are required. Run from the repository root.

```sh
python3 scripts/verify_counterexample.py
python3 scripts/build_papers.py
```

The [proof checker](scripts/verify_counterexample.py) combines the original verification and both extensions, checks [the statements](checks/Counterexample.lean) and 76 exact axiom sets, then runs both kernel replays. It leaves a standalone proof in `.work/Counterexample.lean`. See the [receipt](output/counterexample.json). The [paper builder](scripts/build_papers.py) needs Tectonic 0.17.0. Add `--only-cached` for a populated offline cache.

For the earlier checks, run `python3 scripts/verify.py` to rebuild the [original verification](output/verified.json) and `python3 scripts/verify_patterns.py` for the [fixed-row results](output/patterns.json).

[Program notes](Proof.md) · [Sources and prior work](Sources.md) · [Review and limits](Review.md) · [Publication checklist](PUBLICATION.md)
