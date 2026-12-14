# Verification and review

13 December 2026. Codex reconstructed Andrew Polonsky's published argument and developed the Lean source and checks. Separate Codex reviewers examined the mathematics and the Lean proof. The verification has had internal AI review only. It has had no external peer review.

## Mathematical review

The reviewer compared the [original exposition](https://github.com/mhenglein/TLCA-3-range-property-h/blob/9c3b5644f50634420b5b8880ad0e26691b51eae9/Proof.md), Polonsky's thesis and the formal argument. The review found no blocking gap in capture, finite reduction modulo unsolvables, guarded-tree separation, path exhaustion or the representation of the search.

The review led to five clarifications.

1. The Wadsworth equivalence covers every term bounded by the chosen number of binders. A free neutral head is supplied by a closing argument.
2. The monotonicity proof now spells out how outputs constrain carried terms, and why replacing bottom by identity preserves head convergence.
3. The capture bound counts syntax constructors. A closed head form necessarily has a leading binder.
4. A failed branch erases its payload while the tree can keep producing pairs. Its state is independent of the input.
5. The finite-prefix descent decreases the count of applications and lambdas in a finite reduct.

The compact controller notation and these clarifications were checked against the source after review. They do not change the Lean definitions.

## Lean review

The second reviewer reported no soundness defect. The review covered the least-theory specification, substitution, head convergence, the closed program, divergence, the proof-only choice of a path and finite separation. Its independent copy rebuilt and replayed all 25 modules and checked the same 31 axiom sets. The library source hashes match the primary run.

The independent copy initially had one fewer example in the statement checks. The additional example unfolds the statement of `wadsworth`. The final [contract file](checks/Contracts.lean) passed against both builds. The [standalone file](output/TLCA3.lean) was also run directly and its axiom reports matched the [receipt](output/verified.json).

The two main results and the direct negation of TLCA 3 use exactly `propext`, `Classical.choice` and `Quot.sound`. These are standard Lean principles. The [full list](checks/expected.txt) specifies the exact set for each audited declaration. No admitted proof, native decision shortcut or additional axiom was used. Lean's bundled checker replays proofs using its kernel. It is not a second implementation of the kernel.

## Limits

The Lean witness is existential. The [compact program](Proof.md#the-controller-in-compact-form) gives the construction with named subroutines. The file does not extract a fully expanded lambda term or claim to execute the solvability decision problem. There are no outstanding formal premises for `polonsky`, `exactlyTwo`, `problem3` or `finiteSpectrum`. The scope and source search limits are in the [claim record](Sources.md).

## Working extension

The [extension](extension/OrderedRanges.lean) has a separate [combined receipt](output/patterns.json). It uses the same pinned Lean toolchain and no external packages. The [checker](scripts/verify_patterns.py) verifies hashes against the base receipt before compiling a combined file without project imports. It checks 31 original declarations and 27 extension declarations. The original claims and their axiom sets are unchanged.

Independent internal AI reviews examined the mathematical and Lean arguments. The following distinctions matter.

- The labelled classification uses a single classifier. The finite list of closed arguments varies with the desired family. The theorem includes the empty index type.
- The syntactic preorder respects ℋ. The proof establishes antisymmetry modulo ℋ on the realized values. It does not assert global antisymmetry or identify this relation with observational approximation.
- A finite list and a partial order with least element and binary joins present the lattice. `Table.hasMeet` proves that binary meets exist. The first construction keeps the coordinate indexed by the least element fixed at 1. A second proof, `sampledLattices`, removes it and proves beta reduction to exactly the displayed tuple. The singleton case uses the empty tuple.
- `exactSample` links the labels to actual tuple terms. `triples` checks that three positions suffice to separate joint behaviour from pairwise implications. The two small matrices and their counts in the paper are worked examples. The formal proofs use general constructions.
- No claim of external peer review or mathematical priority is made.

## The unrestricted lattice question

The [new statement checks](checks/Counterexample.lean) use the original `RangeH.H`, `ExactRange` and `RangeH.Frontier.Below`. They expose the three closed outputs, their exact order, the absence of a common upper bound in the image and the actual lambda program. A second check exposes the classifier’s two distinct values and exclusion property. The final check expands the universal claim with closed inputs, antisymmetry modulo ℋ and the universal properties of joins and meets.

- An independent mathematical review checked the head-variable argument and the residual count in the two-block test. It identified the need to update the stored syntax and the executed actions together and to justify completeness and strict comparison again. [Spaced.lean](extension/Spaced.lean) implements both updates. The quiet action repeats the block with one bottom argument twice. This is the same probe used on success with parameter zero.
- An independent Lean review traced the compiled program, divergence, the offset invariant, the three-value enumeration and the use of projection. It checked the common-arity result and the expanded statements. It found no substantive logical gap. The lower bound of three concerns absence of a common upper bound. It makes no assertion about alternative ways a preorder might fail to be a lattice.
- The [combined checker](scripts/verify_counterexample.py) compiles a fresh standalone source, checks [31 original](checks/expected.txt), [27 fixed-row](checks/patterns.txt) and [18 additional](checks/counterexample.txt) exact dependency sets and runs both forms of kernel replay. The [receipt](output/counterexample.json) records the Lean commit, source hashes and each axiom set. The main disproof uses only `propext`, `Classical.choice` and `Quot.sound`.

These were internal AI reviews. The verification proves existence of the object program by construction. It does not print its expanded syntax. No extension to a different order or lambda theory is claimed.

The final mathematical review found no blocking defect. It led to four clarifications in the working paper. We defined the weight of a term, cited Wadsworth’s characterization, identified the substitution and convergence lemmas for `Joint`, and displayed the two successive argument blocks.

The [proof checkpoint](https://github.com/mhenglein/TLCA-3-range-property-h/commit/055ab700c9394caf8d4879c532dc6f65113237c5) includes the 76-declaration receipt. The combined source has SHA-256 `824b6b83e7fe394f47715a7c20710fec3ea86a9bd24d7f64526a9b02bc8cdb91`. The 13 December review found only `main` and no open issues or pull requests. The working paper retains its existing PDF path. The former Markdown exposition now serves as a short program guide.

## Binary meets in unrestricted finite ranges

The [proof checkpoint](https://github.com/mhenglein/TLCA-3-range-property-h/commit/5fecc72be4777c10fda19836364adce6e015b85a) answers the question for the same `Below` preorder. See [Theorem 4.1](paper/FinitePatterns.pdf#page=9) and [its diagram](paper/FinitePatterns.pdf#page=10). A meet must be an output. The seven outputs form a partial order, so the failure persists if values below one another are identified.

- An independent mathematical reviewer checked the possible head variables, the seven inputs and the diagram. The review highlighted why `P D` gives zero and why monotonicity uses compatibility and strictness. The paper names the two pairs explicitly and spells out both cases where an unsolvable argument can be replaced by Ω.
- A separate Lean reviewer traced the two aligned lists of arguments, the all-bottom substitution and the directions of the four implications. They checked the order on representatives and the passage from all closed inputs to the seven labels. A further check compared the table, the expanded meet law and the counting proof against Lean. The proof uses six complete developments only to check the seven specific witnesses. There is no search limit in the exhaustion proof.
- The [public statements](checks/Meets.lean) expand the internal meet law and show the four comparisons with no output between the pairs. [MeetBound.lean](extension/MeetBound.lean) uses the least output to show that every range of at most four values has binary meets. Neither proof assumes global antisymmetry. This left three candidates for the minimum before the marked construction below.

The [checker](scripts/verify_meets.py) checks the earlier 76 declarations and [25 further axiom sets](checks/meets.txt). It builds a standalone source with SHA-256 `ccf90457a864d93b97312f03af96e437e5b8922bad22fd952d530bd23cef1044`. The [receipt](output/meets.json) records ordinary and fresh replay with Lean 4.33.1. The main disproof and the size bound use exactly `propext`, `Classical.choice` and `Quot.sound`. The ambient tuple with label `1100` can be written using `vector`. Its existence has no separate named theorem. The reviews were internal AI checks. Priority is unconfirmed.

## Five is minimal

The [proof checkpoint](https://github.com/mhenglein/TLCA-3-range-property-h/commit/76bd3fae4a2101475d105cc3d51a771e5b871ecb) gives the [five-point order and all larger sizes](extension/Five.lean), with no change to ℋ or `Below`. It also proves [which finite partial orders occur](extension/FiniteOrders.lean). The proof of necessity for the order theorem uses the least output. The [counting argument](extension/MeetBound.lean) excludes missing meets below five even in a preorder.

- The mathematical review checked the three argument counts in the capture proof and the five-point diagram. The range claim applies to the composite program `G X = Γ (λz. X ⟨z T₁, …, z Tₘ⟩)`. No claim about the size of Γ’s range on arbitrary inputs is needed.
- The Lean review checked the runtime and quoted actions, preservation of the mark, exhaustion, the transfer of comparisons to the tags, and the handling of the least point. The old action returned by the scanner is used to force the search. It fixes `I`. The two new actions preserve the tagged terms and Ω.
- [checks/Five.lean](checks/Five.lean) expands the diagram, the universal property of an internal meet, the full partial-order criterion and the program reduction. A list covering the points witnesses finiteness. The proof makes classical choices. Tags are finite terms and the program does not consult an oracle.

[verify_orders.py](scripts/verify_orders.py) checks the previous standalone source hash before adding the marked construction. All 131 axiom sets matched, including [30 additional checks](checks/orders.txt). Ordinary and fresh replay passed. The [original receipt](https://github.com/mhenglein/TLCA-3-range-property-h/blob/76bd3fae4a2101475d105cc3d51a771e5b871ecb/output/orders.json) pins Lean 4.33.1 and records the input hashes. The standalone SHA-256 is `04fbb0dccb39e2539fcad5d5868ec37807a81de32eaa839a471592d61e22f323`. The minimum, spectrum and order theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

These were internal AI reviews. The theorem concerns partial orders that can be realised. General antisymmetry on finite images is a separate question.

## Journal manuscripts

The [previous manuscript checkpoint](https://github.com/mhenglein/TLCA-3-range-property-h/tree/7a1f781f0989de1f074a843a4fe7854ab5bcc9f0/paper) preserves the working versions for comparison. The current papers retain both public PDF paths and the project credit. The [source package](paper/LaTeX.zip) contains both editable papers, their bibliography, the build script and instructions.

- The companion keeps the two closed projections, the capture proof, the finite separation argument and the threshold construction for every positive size. The challenge may be open. The code representing it is closed. The quantifier over closed inputs applies to the entire equivalence.
- The order paper moves the five-point diagram and minimum proof to [Theorems 1.2 and 1.3](paper/FinitePatterns.pdf#page=2). The proof of the order theorem is in [§5](paper/FinitePatterns.pdf#page=11). The three- and seven-point examples are separate proofs. The argument for the minimum uses neither example.
- The proof of capture bounds the head spine by the weight found by the search. Reductions inside the arguments may change that weight. The original order proof reflects both comparisons before applying antisymmetry of the specified finite partial order. The 14 December paper also gives a direct separation by projections.
- Both papers separate mathematical statements from the correspondence with Lean. The five-point diagram and all larger sizes use the proof checkpoint above. The two literal three-row matrices remain paper examples. Lean proves existence of suitable rows.

An independent AI reader compared the two revisions with the previous manuscripts. The order proof now explains why the least-element argument applies to every closed program. The companion distinguishes the symmetric certificate for equality from the one-sided approximation used for monotonicity. These corrections affect the exposition. The Lean proofs were unchanged during typesetting.

We checked the declaration links against pinned source lines, inspected every rendered page and reproduced both the standalone and modular verification records. The [build command](PUBLICATION.md) also runs from the extracted source package. The [permanent publication standard](AGENTS.md) covers future updates.

A second independent reading led to explicit structural rules in both papers and a separate head-spine lemma in the order paper. The lemma [`markedSpan`](https://github.com/mhenglein/TLCA-3-range-property-h/blob/76bd3fae4a2101475d105cc3d51a771e5b871ecb/extension/MarkArity.lean#L124) only needs reductions from the term being searched. That term can be open. The marked expression it reaches uses closed tags and only the declared free variables before substitution. The range still counts closed inputs exclusively.

## Mutual comparison, 14 December 2026

**Open.** The [question](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1) concerns equality in the original ℋ. We checked `H`, `Below`, `Approx`, `Twin`, `ExactRange` and `AntisymmetricImage` before any further quotient. The [proof notes](Proof.md#mutual-comparison) give the next decisive question for a single erasure after copying, and a separate test via complete developments. The conditional classification leaves preorders with ties at the least point untreated. No strict witness is asserted.

- Local proof commits `56812e1`, `9afa78c`, `c6f10aa`, `ae90828`, `51f94b4`, `3a0e4e6`, `fbefca8`, `44618bf`, `92fb6d1` and `952608abdec05a240b637366bea5e1414fbb13be` extend the unchanged 131-check standalone source. The [expanded comparison checks](checks/Comparison.lean) restate results using the original relations and ordinary β where relevant. The [checker](scripts/verify_orders.py) verifies that earlier source hash before including the comparison files.
- Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` accepted all **392 exact axiom sets**. Both ordinary and fresh kernel replay passed. Of the [261 further audits](checks/comparison.txt), 26 are axiom-free, 15 use only `propext`, 98 use `propext` and `Quot.sound`, and 122 also use `Classical.choice`. See the [receipt](output/orders.json). Standalone SHA-256 `4ca3c861234dbaa5c8ab327d101192455c69b9a28a1025f94ad724dfe8016f18`.
- A separate internal AI reader checked the complete manuscript against the preceding version and the statements and proofs in Lean. The review distinguished equality reflection from order reflection, checked that the fixed-input program need not have finite range and confirmed that size three suffices without a minimality claim. We clarified the different uses of ∼ in the two papers, included both directions of copying a contraction at an erased function and specified β-incomparability of the two endpoints. The antichain and size results give arbitrarily large finite antichains and a bound on the maximum over components, with no assertion about a single infinite antichain or fixed position.
- The reader also checked [Theorem 6.3](paper/FinitePatterns.pdf#page=15) and its [proofs](extension/TiedMeets.lean). At five the order is forced if a meet is missing. For six values and both failures, [`sixShape`](extension/MeetShape.lean) restores the omitted point with full ℋ-separation. The doubled point can be any specified nonleast point if the general implication fails. We made the size hypothesis and the choice of a least representative explicit.
- Independent internal readings checked the [linear growth rate](extension/Rate.lean), the [parallel step counts](extension/Rounds.lean) and the [revised argument](paper/FinitePatterns.pdf#page=17). The test quantifies over all target indices. We draw no conclusion about sufficiency of a single fixed index. We clarified the erasure case in monotonicity of complete development and the minimization over both forms of return. A longer reduction alone is inconclusive. In particular, reducing inside an unsolvable argument can cost additional steps with no effect on the ℋ-class.
- An independent internal reader checked the two de Bruijn substitutions in the [delayed example](extension/ParallelPeak.lean), the head costs in `twinBetween`, the first shorter return in `delayedShortcut` and [§6.6](paper/FinitePatterns.pdf#page=18). With h = n+3 the paper and Lean agree. We strengthened the conclusion by applying the same developments to any structural enlargement of the lower endpoint. Once the lower term reaches I there is no freedom left at either constructor. The example refutes a uniform finite cutoff for the minimality test, leaving the original question and possible syntax-dependent bounds open.
- An independent internal reader checked the [lifting lemma](extension/Pruning.lean), [factorization](extension/Factor.lean), [local preservation argument](extension/Protection.lean) and [§6.7](paper/FinitePatterns.pdf#page=19). The [sharpened test](extension/Mixed.lean) takes the [least structural upper bound](extension/Boundary.lean) of the copies and minimizes the live size of the offending pruning. An erased subtree may change syntax without changing live size. The original and mixed expressions must be closed, so the intervening reduct is closed too. The context can bind variables of either payload, and protection quantifies over open prunings too. We specified freshness of the pair binder and distinguished the [loss of a transport path](extension/CopyRate.lean) from the [failure to match even an individual pruning](extension/CopyGap.lean).
- A separate internal reader checked [§6.8](paper/FinitePatterns.pdf#page=21), the [least pruning](extension/Support.lean), [paired steps](extension/Paired.lean), [order embedding](extension/Plans.lean) and [template argument](extension/Demand.lean). We added the equivalence for two prunings of a common term and the [five self-support conclusions](extension/CopySupport.lean). The unrestricted converse fails by the one-level offset in Example 6.7, an informal consequence of the tree calculation. No converse is assumed for a pruning and its original term. The [height argument](extension/SupportHeight.lean) uses a maximum over finite chain lengths with no computability claim.
- An independent reader checked the [embedding](extension/Register.lean), the [coding lemma](extension/OneRedex.lean), the [two fixed projections](extension/TwoProbes.lean) and [§6.9](paper/FinitePatterns.pdf#page=23). The register proof uses solvability on both sides of a directed comparison at each exposed layer. We made the order of pruning and substitution explicit. The deletion in the second copy yields a reduction to F(λz.Ω) and an equality in ℋ to FΩ. The projection test still quantifies over all closed inputs when counting values. The proof revision and all 62 receipt hashes were independently checked.
- Tectonic 0.17.0 built both papers sequentially in clean directories. All 7 pages of the companion and 27 pages of the revised [order paper](paper/FinitePatterns.pdf) were rendered and inspected. The build checks found no outstanding warnings. We checked the declaration links against their pinned revisions and the local links against the proof checkout. A separate build from the extracted [source package](paper/LaTeX.zip) reproduced both PDFs and the archive byte for byte. The companion PDF is unchanged. The order PDF has SHA-256 `7fc0095125156a173c209557560ea061a84a57290d79787f31a61d5baee480e0` and the archive has SHA-256 `8f63177a0d9c043411073cf43ba4e2d8c7ae9c02cff0827dbac174e0989b851d`.

The review was internal. It provides no claim of peer review or priority. The new proof links in the PDF refer to a local checkout at the stated proof revision.
