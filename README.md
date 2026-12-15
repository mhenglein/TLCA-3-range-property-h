# TLCA 3. The range property for ℋ

**Andrew Polonsky already solved this problem.** [TLCA Problem 3](https://tlca.di.unito.it/opltlca/opltlcasu10.html) asks whether a closed lambda term on all closed inputs must be constant or have infinitely many values. Equality is in ℋ, the least lambda theory equating all unsolvable terms. Polonsky proved that **every positive finite size occurs**. This project verifies his result in Lean 4. See [his thesis, §6.5](https://www.skolemmachines.org/related/a.pdf#page=109) and [his 2012 paper](https://doi.org/10.2178/jsl.7704080).

**Five values suffice for a missing meet, and five is minimal.** The [working paper, Theorems 1.2 and 1.3](paper/FinitePatterns.pdf#page=2) and [Lean proof](extension/Five.lean) answer a separate question about order. A meet is the greatest common lower bound **among the outputs**. We compare ℋ-classes by the least preorder compatible with application and abstraction that contains ℋ and `Ω ≼ T` for every term.

[The comparison paper](paper/FinitePatterns.pdf) now treats the middle call and two growing examples. The [formal development](extension/ActiveCalls.lean) studies the calls a comparison must use. Antisymmetry remains open.

The smallest example has exactly these five labels, ordered bit by bit with `0 < 1`.

```text
0000  1000  0100  1110  1101
```

The common lower bounds of `1110` and `1101` are `0000`, `1000` and `0100`. The last two are incomparable. A meet would have to be `1100`, which never occurs. Every range of [at most four values](extension/MeetBound.lean) has all binary meets. At **every finite size from five up**, there is a range without one. At five, [every such range](extension/MeetShape.lean) has exactly the displayed order up to relabelling.

**Which finite partial orders occur?** [Exactly those with a least element](extension/FiniteOrders.lean). The construction gives the input a tuple of marked arguments. It can select a supplied mark or lose all marks. By choosing what the marks contain, we control their order.

**Does mutual comparison imply ℋ-equality? Open.** We count the original ℋ-classes. By [Theorem 6.2](paper/FinitePatterns.pdf#page=14), checking **all ranges of exactly three values** is equivalent to checking all terms, including open terms. The same holds at any one fixed size from three up. Even [two fixed inputs](paper/FinitePatterns.pdf#page=24), the first and second projections, suffice for the comparisons. We still count values on **all** closed inputs. If a counterexample exists, [every finite preorder with a unique least point](extension/Preorders.lean) occurs. The construction leaves size two and ties at the least point open.

[Theorem 6.3](paper/FinitePatterns.pdf#page=15) gives a second test. A range with both a missing meet and two distinct mutually comparable values exists at size `n` exactly when `n ≥ 6` and the general implication fails. At six, the only possible shape duplicates one point of the five-point diagram.

A [test on two inputs](extension/FixedInputs.lean) asks whether `F I ≼ F Ω` implies `F I =ℋ F Ω` for every closed `F`. This is equivalent to the open question, even without a range bound on `F`.

[Theorem 6.45](paper/FinitePatterns.pdf#page=40) isolates the gap in a reduction argument. Start with one term and take two paths using only two specified β moves. Each contraction immediately returns an abstraction. If the results are structurally comparable, every term structurally between them equals both in ℋ. **Does this still hold if we first develop all current redexes once on each side?** That single change gives the full open question. The [proof notes](Proof.md#mutual-comparison) explain why the intermediate term matters.

[Theorem 6.50](paper/FinitePatterns.pdf#page=44) narrows the question further. Remove selected delays after each path. Each removal discards `I` and returns an application already ending in `I`. Unequal stacks of these removals at corresponding disjoint positions [preserve agreement](extension/FinalRuns.lean). A failure requires a second discrepancy inside the operators. The [exact test](extension/MarkerCriterion.lean) asks about the middle operator applied to `I`. In a [checked example](extension/OffsetExample.lean) both structural comparisons are proper, yet all three applications agree in ℋ.

Suppose two reductions from one term give structurally comparable results. Both results and every structural intermediate agree in ℋ if one reduction meets any of these conditions.

- It is [weak](paper/FinitePatterns.pdf#page=29). No redex it contracts uses a variable bound by its context.
- It is [a single step with a closed β-normal operator](paper/FinitePatterns.pdf#page=31). Its argument can be open.
- It uses [a class of redexes satisfying a depth bound](paper/FinitePatterns.pdf#page=34). This allows repeated [guarded copying](extension/GuardedCopies.lean) under binders.

There is also a [test on both paths](paper/FinitePatterns.pdf#page=39) that allows arbitrary copying, including repeated self-application. See also the [single deletion](paper/FinitePatterns.pdf#page=24).

[The one-run criterion](extension/CallIntervals.lean#L64) reduces antisymmetry to a comparison between two applications on a single deterministic run. It allows either time order. In a proper run satisfying the crossing hypotheses, [consecutive selected calls with normal operators](extension/AdjacentNormal.lean#L76) must be at least two events apart. Whether the comparison always forces equality in ℋ remains open.

**What happens at two events?** Fix the same operator `D = λx.x I` at both calls. Suppose `D A` reaches `D B` in two root events. Reduce the arguments separately and choose a structural intermediate `Z`. Must `D Z` agree with `D A` in ℋ? [Theorem 6.70](paper/FinitePatterns.pdf#page=60) shows this is the full open question, even with closed arguments and solvable calls. [Repeating the test](extension/DoubleRows.lean) at every second event for any prescribed length gives the same question.

**What would a counterexample require?** [Section 7 of the comparison paper](paper/FinitePatterns.pdf#page=62) and the [full two-event notes](TwoEvent.md) study the equivalent test with one free input. For a strict comparison, [every common reduct](extension/TwoEventJoin.lean#L86) requires both paths to copy a term containing a lambda. Every path from the lower endpoint also crosses the same threshold, chosen before the common reduct. The proof leaves open whether the copying and crossing must interact. No strict counterexample is known.

[The proof notes](Proof.md#mutual-comparison) explain which growing examples the argument and forwarding tests exclude. A [closed example without a tie](paper/FinitePatterns.pdf#page=59) passes the return tests inside every reduct.

These results have had internal AI review. Priority is unconfirmed.

## How the examples fit together

| Construction | Result |
| --- | --- |
| [Fixed rows](extension/OrderedRanges.lean) with tests `Ξ (X Rᵢ)` | Exactly the finite nonempty lattices. Equal argument counts also guarantee a greatest output when classifiers differ but each takes its two distinct values at `I` and `Ω`. |
| [Two tests](paper/FinitePatterns.pdf#page=7) with a [modified classifier](extension/Spaced.lean) | `⟨P X, P (X Ω)⟩` gives `00`, `10`, `01` on `Ω`, `I`, `λu.I`. All meets exist. The last two values have [no common upper bound](extension/NoLattice.lean). Three is minimal for that failure. |
| [Four tests](extension/MeetExample.lean) with the same classifier | The [shift argument](extension/MeetShift.lean) excludes `1100`. This gives a [seven-value example](extension/NoMeets.lean) without a meet. |
| [Marked arguments](extension/MarkFamily.lean) | The [capture proof](extension/MarkCapture.lean) controls the entire range. The [comparison proof](extension/MarkOrder.lean) recovers the chosen order. |

## Read the papers

| Reading copy | Editable source | Lean proof |
| --- | --- | --- |
| [Verifying Polonsky’s counterexample (PDF)](paper/TLCA3.pdf) | [LaTeX](paper/TLCA3.tex) | [Standalone verification](output/TLCA3.lean) |
| [Which finite orders occur as ranges in ℋ? (PDF)](paper/FinitePatterns.pdf) | [LaTeX](paper/FinitePatterns.tex) | [Finite orders](extension/FiniteOrders.lean), [minimum and spectrum](extension/Five.lean) |

**15 December 2026.** The [two-event supplement](paper/FinitePatterns.pdf#page=62) gives a single threshold for every common reduct. See the [checked statement](https://github.com/mhenglein/TLCA-3-range-property-h/blob/33977d775530ebe2fc81a2bfe0d222767fb44300/extension/TwoEventJoin.lean#L86) and [replay instructions](#reproduce). The general equality question remains open.

[Download both papers as a standalone LaTeX package](paper/LaTeX.zip). It includes the editable sources, all diagrams, [shared bibliography](paper/references.bib), build instructions and script.

## Reproduce

Use [Lean 4.33.1](lean-toolchain) and Python 3.9 or later. No external Lean packages are required. Run from the repository root.

```sh
python3 scripts/verify_orders.py
python3 checks/TwoEvent.py
python3 scripts/build_papers.py
```

The [proof checker](scripts/verify_orders.py) combines the original order proofs, checks the expanded [order](checks/Five.lean) and [comparison](checks/Comparison.lean) statements and 1747 exact axiom sets, then runs ordinary and fresh kernel replay. It writes the standalone source to `.work/Orders.lean`. See the [receipt](output/orders.json). The separate [supplement checker](checks/TwoEvent.py) uses this verified source as its starting point. With the supplement, 2,259 exact axiom sets and both kernel replays passed. See the [expanded statements](checks/TwoEvent.lean) and [replay record](TwoEvent.md#replay).

To build just the papers, run `python3 scripts/build_papers.py` at the root of the checkout or extracted package. The [paper builder](scripts/build_papers.py) uses Tectonic 0.17.0. Add `--only-cached` for a populated offline cache.

Earlier checks remain available for [Polonsky’s result](output/verified.json) (`scripts/verify.py`), [fixed rows](output/patterns.json) (`scripts/verify_patterns.py`), the [three-value example](output/counterexample.json) (`scripts/verify_counterexample.py`) and the [seven-value example](output/meets.json) (`scripts/verify_meets.py`).

[Program notes](Proof.md) · [Sources and prior work](Sources.md) · [Review and limits](Review.md) · [Publication checklist](PUBLICATION.md)
