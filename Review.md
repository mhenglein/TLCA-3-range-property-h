# Verification and review

13 December 2026. Codex reconstructed Andrew Polonsky's published argument and developed the Lean source and checks. Separate Codex reviewers examined the mathematics and the Lean proof. The verification has had internal AI review only. It has had no external peer review.

## Mathematical review

The reviewer compared the [proof](Proof.md), Polonsky's thesis and the formal argument. The review found no blocking gap in capture, finite reduction modulo unsolvables, guarded-tree separation, path exhaustion or the representation of the search.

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
