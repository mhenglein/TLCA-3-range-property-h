# TLCA 3. Range property for ℋ

**Andrew Polonsky already solved this problem.** The main paper verifies his results in Lean 4. It makes no claim to a new solution. A separate working paper studies what happens when one input is tested several ways.

Polonsky showed that the range property fails for ℋ. He constructed a term with exactly two values and showed that every positive finite range size occurs. See [his thesis, §6.5, Theorem 61 and Remark 63](https://www.skolemmachines.org/related/a.pdf#page=109) and [his 2012 paper](https://doi.org/10.2178/jsl.7704080).

[TLCA Problem 3](https://tlca.di.unito.it/opltlca/opltlcasu10.html) asks whether every closed lambda term acts on closed inputs either as a constant or with infinitely many distinct values. Equality is in ℋ, the least beta theory identifying all unsolvable terms.

For the term proved here, the first projection `λa b.a` gives the same value as the identity `I`. The second projection `λa b.b` gives the same value as the divergent term `Ω`. These two values differ in ℋ and exhaust the range on **all closed inputs**. Both projections are solvable.

## Papers

| Paper | Editable source | Compiled paper |
| --- | --- | --- |
| Verifying Polonsky’s counterexample to the range property in ℋ | [LaTeX](paper/TLCA3.tex) | [PDF](paper/TLCA3.pdf) |
| Finite patterns from Polonsky’s two-valued term (working paper) | [LaTeX](paper/FinitePatterns.tex) | [PDF](paper/FinitePatterns.pdf) |

Both sources include their references and any diagrams. Build both PDFs from the repository root with Python 3.9 or later and Tectonic 0.17.0.

```sh
python3 scripts/build_papers.py
```

The [build script](scripts/build_papers.py) builds each paper in a fresh directory. Use `--only-cached` if all Tectonic resources are already available locally. See the [paper update checklist](PUBLICATION.md).

## Verification of TLCA 3

- [Read the proof and examples](Proof.md). The first test and the three-value example can both be checked by hand.
- [See the sources and scope](Sources.md), including how the Lean construction differs from the thesis.
- [Open the self-contained Lean file](output/TLCA3.lean) or the [modular source](RangeH.lean).
- [Inspect the checks](checks/Contracts.lean), [exact axiom sets](checks/expected.txt), [verification receipt](output/verified.json) and [review record](Review.md).

## Reproduce

Use Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Lake and the bundled `leanchecker` come from the same toolchain. The project has no external Lean packages. From this folder, the standalone check is

```sh
lean output/TLCA3.lean
```

For a clean rebuild, all checks and both forms of kernel replay, use Python 3.9 or later.

```sh
python3 scripts/verify.py
```

The [verifier](scripts/verify.py) builds a temporary source-only copy inside this folder, checks the public statements, compares exact axiom sets, compiles the single file with Lean alone, then replays every module and the full import closure in a fresh environment. It regenerates both output files only after success. The receipt includes SHA-256 hashes. To work on the source incrementally, run `lake build RangeH`.

## What Lean proves

| Theorem in namespace `RangeH` | Claim |
| --- | --- |
| [`correctTheory`](RangeH/Statement.lean) and [`wadsworth`](RangeH/Solvability.lean) | The least congruence has the required equations. Absence of a head normal form agrees with failure to solve the closed term by arguments. |
| [`polonsky`](RangeH/Doubleton.lean) | One closed term satisfies both the two-value claim and the worked example. |
| [`exactlyTwo`](RangeH/Doubleton.lean) | The values at I and Ω differ. On every closed input, agreement with the first is equivalent to disagreement with the second. |
| [`problem3`](RangeH/Doubleton.lean) | Negation of the original singleton-or-infinite statement. |
| [`finiteSpectrum`](RangeH/Spectrum.lean) | A range of exactly n attained, pairwise distinct values covering every closed input exists if and only if n is positive. |
| [`identityInfinite`](RangeH/Statement.lean) | The identity has infinitely many inequivalent outputs. |

The proof exhibits closed object-language programs through existence theorems. It does not print the full expanded lambda term. Classical choice is used in the proof, including selection of the path. The lambda term itself performs a search and examines finite states. It has no solvability oracle. The construction changes how Polonsky's tree carries the input and finishes a successful test. The [source record](Sources.md) explains the differences.

## Working extension

Fix a finite list of closed rows `Rᵢ`. For each closed input `X`, record which tests `Ξ (X Rᵢ)` equal `Ξ I` in ℋ. As the rows vary, the possible families of positive sets are exactly those containing the empty and full sets and closed under intersection. Three tests can give **five or eight** joint answers while every pair allows the same four answers.

The [Lean extension](extension/OrderedRanges.lean) also realizes every nonempty finite lattice given by a list, a partial order, a least element and binary joins. The theorem `sampledLattices` uses exactly the displayed tests on the nonbottom positions. It uses the least compatible preorder containing ℋ and `Ω ≼ T` for every term `T`. The classification concerns the displayed tests. Whether arbitrary finite-range terms satisfy the same restriction remains outside the result. Novelty is unconfirmed.

```sh
python3 scripts/verify_patterns.py
```

The [extension checker](scripts/verify_patterns.py) joins the pinned standalone proof and the extension in a clean directory. It compares [31 base](checks/expected.txt) and [27 extension](checks/patterns.txt) axiom sets and runs both kernel replays. See the [combined receipt](output/patterns.json) and [research scope](Sources.md#working-extension).
