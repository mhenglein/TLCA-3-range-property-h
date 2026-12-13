# Source and claim record

Checked on 13 December 2026. This project verifies Andrew Polonsky's solution to TLCA Problem 3 in Lean 4. It makes no claim to a new theorem or to the first formalization.

## Primary sources

1. [TLCA, Problem 3](https://tlca.di.unito.it/opltlca/opltlcasu10.html). The question is Barendregt's, submitted by Statman. The required domain is all closed terms. The equality is the least lambda theory equating unsolvables. The site records a negative solution and a two-element range. The publication venue below follows the publisher, correcting the site's journal label.
2. [Andrew Polonsky, *Proofs, Types, and Lambda Calculus*](https://www.skolemmachines.org/related/a.pdf#page=91). The available thesis copy is dated December 2010. See §6.2, printed pp. 90-93, for solvability, the Wadsworth characterization and the theories. See [§6.5, pp. 108-114](https://www.skolemmachines.org/related/a.pdf#page=109) for Definitions 57-60, Theorem 61 and Remark 63. This was the detailed primary proof used here. The argument in §6.6 about other possible terms is unnecessary.
3. [Andrew Polonsky, *The range property fails for H*](https://doi.org/10.2178/jsl.7704080), *The Journal of Symbolic Logic* 77(4), 1195-1210, December 2012. The [publisher's abstract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/range-property-fails-for-h/E91628EDDAD77AE68861FAD22E4FFDBB) explicitly states the result and the generalization to arbitrary finite ranges. Only the abstract and bibliographic record were accessible for the journal article. The reconstruction follows the detailed proof in the thesis.

## Other literature

- [Henk Barendregt, *Towards the range property for the lambda theory H*](https://ftp.science.ru.nl/CSI/CompMath.Found/Range.pdf) is an earlier attempt in the other direction. The construction here does not use its proposed general argument.
- [René David and Karim Nour, *About the Range Property for H*](https://lmcs.episciences.org/849/pdf), LMCS 10(1:3), 2014, gives sufficient conditions for an infinite range. It does not rule out the finite constructions.
- [Giulio Manzonetto, *A Lambda Calculus Satellite*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.3/LIPIcs.FSCD.2023.3.pdf#page=6), FSCD 2023, p. 3:6, summarizes Chapter 10 of the book. It distinguishes ℋ from theories identifying equal Böhm trees and credits Polonsky's two-element example.
- Later-result searches combined the author's name with “range property”, “finite”, “sensible lambda theories”, “Lean”, and “2025” or “2026”, including a search restricted to arXiv after 2023. They did not establish a further restriction or a different finite spectrum.

## Formalization search

A bounded public search covered Lean, Coq and related lambda calculus developments. GitHub code queries used up to ten results each. The Lean query for Polonsky and range returned one bibliography match about deep induction. The searches for RangeProperty with unsolvable in Lean, and for the exact paper title, returned no matches. The repository searches for the author and range property in README files, and for lambda with unsolvables in Lean, returned no matches. These are negative search results with index and phrasing limits.

Related results include [Lean-Metatheory's confluence development](https://github.com/dominique-unruh/Lean-Metatheory/blob/bc2d1921b2c67c1cc6712ecb0b3ff8d9b5ed7900/Metatheory/Lambda/Confluence.lean), [Czajka's infinitary confluence development](https://github.com/lukaszcz/infinitary-confluence/tree/72068701ffb35003f773994d4ed47d1eaadc19ca), [the HOL4 Böhm tree development](https://github.com/HOL-Theorem-Prover/HOL/blob/558dc9286c5b07947e012b56b26f89ead93fb265/examples/lambda/barendregt/boehmScript.sml) and [Larchey-Wendling's Coq lambda calculus](https://homepages.loria.fr/DLarchey/Lambda_Calculus/). None of the inspected material supplied a matching Lean theorem about the closed range in ℋ. No such proof was available to pin and replay. No code from those projects is a dependency.

## What differs from the source

- The enumeration includes open syntax internally. This permits a short diagonal enumeration. Exhaustion uses the listing at a closed input, where the challenge itself is closed.
- The successful block uses syntax size for a bound and extra identity arguments. Thus the residual constant function is discharged within that same block.
- A failed search or a detected earlier wrong prediction erases the carried argument. Pair constructors remain visible. This lets a finite reduction argument establish distinction without any rule of equality for infinite trees.
- Several copies of the same classifier are combined along a monotone chain. The explicit threshold proof implements the finite-size idea in Remark 63.
- The results concern ℋ alone. No eta, omega-rule, general scope conjecture, or universal characterization of finite-range terms is used.

## Working extension

The [working paper](paper/FinitePatterns.pdf) asks which joint outcomes occur for a finite vector of tests of the form `Ξ (X Rᵢ)`. The same closed input is used at every position. This is a separate question from the cardinalities in Polonsky’s work.

- The stability argument is a direct proof for head convergence on compatible rows. Gérard Berry established classical stability results. See [Barendregt, §14.4, Theorems 14.4.8 and 14.4.10](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/LambdaCalculus/Barendregt1984TheLambdaCalculus.ItsSyntax%2BSemantics.RevisedEdition.pdf#page=200). [Sieber’s work on logical relations](https://www.cambridge.org/core/books/abs/applications-of-categories-in-computer-science/reasoning-about-sequential-functions-via-logical-relations/30985C5B8FF520E2808B3C9474C6087F) provides related background for typed PCF.
- The representation of finite lattices by closed sets is standard. See [Ganter, Rudolph and Stumme, *Explaining Data with Formal Concept Analysis*](https://iccl.inf.tu-dresden.de/w/images/4/49/IntroFCA-RW2019.pdf#page=28). The working result connects a particular family of lambda terms to these systems. It also proves strict comparison of the two output classes under a specified syntactic preorder.
- [Polonsky’s thesis, §6.6](https://www.skolemmachines.org/related/a.pdf#page=115) studies a general structural question conditional on the Scope Lemma. The proof here does not assume that conjecture. It leaves the structure of arbitrary finite ranges unsettled.
- A bounded search on Polonsky, ordered finite ranges, stability, solvability, test patterns and closure systems found no direct statement of this classification. That search does not establish priority. The full journal paper and the detailed treatment in [*A Lambda Calculus Satellite*, §10.1](https://www.irif.fr/~gmanzone/papers/toc.pdf#page=5) remain important comparisons before making a novelty claim.
