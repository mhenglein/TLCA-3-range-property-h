# Source and claim record

Checked on 13 December 2026. This project verifies Andrew Polonsky's solution to TLCA Problem 3 in Lean 4. The original result is due to Polonsky. Priority for the separate order results and for the formalization is unconfirmed.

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
- [Polonsky’s thesis, §6.6](https://www.skolemmachines.org/related/a.pdf#page=115) studies a general structural question conditional on the Scope Lemma. The proof here does not assume that conjecture. It classifies fixed rows. The counterexample below rules out a universal lattice restriction.
- A bounded search on Polonsky, ordered finite ranges, stability, solvability, test patterns and closure systems found no direct statement of this classification. That search does not establish priority. The full journal paper and the detailed treatment in [*A Lambda Calculus Satellite*, §10.1](https://www.irif.fr/~gmanzone/papers/toc.pdf#page=5) remain important comparisons before making a novelty claim.

## Does the lattice restriction extend to all finite ranges?

The [working paper, §3](paper/FinitePatterns.pdf#page=7) and [Lean proof](extension/NoLattice.lean) answer **no** for the least compatible preorder containing ℋ and Ω below every term. This question concerns the order on output classes, beyond the size question in TLCA 3. The counterexample uses a variation of Polonsky’s classifier. We use the thesis for the original construction, including the method of monitoring wrong predictions. The separation argument uses the finite certificates from the project’s independent reconstruction.

Before formalizing this extension we checked the original statement, Polonsky’s construction and remarks on larger ranges, and the sources above. We also checked the following related work.

- [Peter Selinger, *Order-Incompleteness and Finite Lambda Reduction Models*](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf) studies restrictions on partially ordered models complete for β or βη. Here the theory is ℋ and we prove antisymmetry only on specific images.
- [Giulio Manzonetto, Andrew Polonsky, Alexis Saurin and Jakob Grue Simonsen, *The Fixed Point Property and a Technique to Harness Double Fixed Point Combinators*](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf) treat the number of fixed points, including failure of the fixed point property in sensible theories. The present question concerns all outputs of a closed program. It does not require them to be fixed points.

A bounded search for ordered finite ranges, upper bounds, lattices, solvability and related work after 2023 found no direct statement of this order obstruction. GitHub searches in Lean for `Polonsky unsolvable`, `sampledLattices` and `RangeProperty lattice lambda` found this project and an unrelated reference to Polonsky’s work on extensionality. No matching proof was identified to replay. The search has indexing and access limits, including the journal and book limitations above. Priority is unconfirmed.

The proof uses two different numbers of arguments. Providing the same number at every position always permits the all-positive output, even for different classifiers with the required two-value law. The counterexample has all meets and its order is antisymmetric on output classes. This example alone leaves the meet question unanswered.

## Must every finite range have binary meets?

The [seven-element example](paper/FinitePatterns.pdf#page=9) answers **no** under the same preorder. The [statement checks](checks/Meets.lean) require a greatest lower bound attained by the program on a closed input. A tuple in the surrounding calculus alone does not suffice.

Before attempting this proof we revisited the TLCA statement, Polonsky’s thesis §§6.5–6.6 and the accessible journal record. We also checked David and Nour’s sufficient conditions for infinite range and Manzonetto’s FSCD summary cited above. The thesis’s conditional discussion of scope is separate from the order question.

A bounded literature search combined Polonsky, finite ranges, ordered term models, binary meets, greatest lower bounds and meet-semilattices, including recent work after 2022. GitHub code searches in Lean used `Polonsky HasMeets`, `unsolvable semilattice lambda`, `ExactRange Below` and `lattice Polonsky solvability`, with up to eight results per query. No matching theorem or Lean proof appeared in the material inspected. This leaves the access and indexing limits above in place.

The example uses the two-block modification of Polonsky’s program from §§3.3–3.5, a shift with different initial arguments, and two calls with the input used inside its own argument list. The proof of the [lower bound of five](extension/MeetBound.lean) uses only a least output and counting. The next section gives the sharp bound.

## Is five the minimum?

Yes. The [exact spectrum](extension/Five.lean) is all finite sizes at least five. The stronger [finite order theorem](extension/FiniteOrders.lean) characterizes the partial orders that occur. It leaves open here whether the induced preorder is antisymmetric on every finite range.

We checked the original statement, the publisher’s record, [Polonsky’s Remark 63 on printed page 114](https://www.skolemmachines.org/related/a.pdf#page=115) and the conditional structure discussion in §6.6, including Theorem 85. Remark 63 explicitly mentions a single tunnel with multiple survivors. Polonsky deserves credit for that observation as well as the cardinalities. We use his guarded construction and an action on marked arguments. Our proof of the order result does not assume the Scope Lemma. We checked the discussion of infinite ranges in David and Nour and the later FSCD summary cited above.

The literature search covered five- and six-element images, ordered term models, finite partial orders with a least element, binary meets and lower bounds. It included recent-result searches from 2023 onward and a further search for the one-tunnel construction. GitHub code searches in Lean, with up to eight matches per query, returned no results for `Polonsky finiteRange`, `meetSizeBound`, `HasMeets ExactRange`, `unsolvable leastOutput` and `Polonsky five`. Even a known identifier from this project was absent. This limits what can be inferred from search indexing.

We did not find the order characterization or the sharp meet bound in the material inspected. The full journal article and the book chapter remain unchecked. We make no claim of priority for the mathematics or formalization.

## Does mutual comparison imply equality in ℋ?

The [open question and reductions](paper/FinitePatterns.pdf#page=13) concern the least compatible preorder containing ℋ and every `Ω ≼ T`. We found no answer in the material checked on 14 December 2026. In particular, the size construction in [Polonsky’s thesis, Remark 63 and §6.6](https://www.skolemmachines.org/related/a.pdf#page=115) and the conditions for an infinite image in [David and Nour, §5](https://lmcs.episciences.org/849/pdf#page=17) do not supply an antisymmetry proof here.

[Peter Selinger, *Order-incompleteness and finite lambda reduction models*](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf#page=3), Theoretical Computer Science 309 (2003), 43–63, gives a related obstruction for β and βη. Proposition 2.1 puts a distinct term between two β-equal terms under a putative nontrivial order. In the [specific construction in §4.4.2](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf#page=12), the head call `f y x` repeats with a changed argument and never reaches a head variable. Those terms are all unsolvable, hence already equal in ℋ. This exclusion is informal. The present question is about the stated syntactic relation on ℋ-classes. It does not ask for a classification of ordered models.

Three further comparisons concern the limits of semantic tests. In [*Graph lambda theories*](https://iris.unive.it/handle/10278/29633) (2008), Bucciarelli and Salibra conjectured that the least sensible graph theory is ℋ. An order model with Ω least, monotone operations and equality exactly ℋ would suffice here. We do not assume such a representation. [Dezani-Ciancaglini, Dundua and Honsell, *Lambda Galore*, Theorem 14](https://link.springer.com/chapter/10.1007/978-3-032-22730-0_13) separate particular fixed point combinators in a sensible type theory. This gives no general separation theorem for the classes in question. [*Ohana Trees and Taylor Expansion for the λI-Calculus*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2025.12) studies annotations that retain free variables in the λI-calculus. Here arbitrary erasure is allowed in β, and ℋ also identifies unsolvables even when their free variables differ.

A further comparison is [Dezani-Ciancaglini, Dundua, Giannini and Honsell, *Sensible Intersection Type Theories*, §6](https://arxiv.org/pdf/2603.04004#page=18) (2026). They discuss whether a filter model has theory exactly ℋ and distinguish identifying all closed unsolvables from interpreting every unsolvable by the least element. The present local copying test needs neither a filter model nor a continuity hypothesis. We found no resolution of the syntactic comparison question there.

The [one-redex test](paper/FinitePatterns.pdf#page=23) is related to work on representing programs as normal forms. [Mogensen (1992)](https://doi.org/10.1017/S0956796800000423) gives a normal-form encoding for self-interpretation. [Brown and Palsberg (2016), §3.3](https://web.cs.ucla.edu/~palsberg/paper/popl16-full.pdf#page=4) put a polymorphic identity at applications in System Fω. [Lynn’s discussion of a shallow encoding](https://theory.stanford.edu/~blynn/lambda/) credits [Mogensen (2000)](https://researchprofiles.ku.dk/en/publications/linear-time-self-interpretation-of-the-pure-lambda-calculus-lectu/) and uses markers at both applications and abstractions. We have not checked the full 2000 article. Here the same marker at abstractions alone lets one copy check the whole code for erasures while another runs it.

We also checked two preprints posted on 12 December 2026. In [Xuyang Peng, *Order completeness of the untyped λ-calculus*, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2612.01329v1#page=1), the embedded term algebra is an antichain. A least element of an auxiliary poset need only be least in its own image. That result does not put Ω below every term. The [rank and projection arguments in *Double Fixed Points and Uniform Universal Generators*, §3](https://hexagonmath.org/pdf/2612.01327v1#page=5) and [its termination proof](https://hexagonmath.org/pdf/2612.01327v1#page=24) are the basis for our root-event test. Our Lean proof carries two coordinates, groups events by outer contraction and aligns the two projected lists by counting. Both sources are Hexagon preprints. We checked the arguments used here and did not audit the author’s formalizations.

Additional searches covered orderability of the least sensible theory, compatible orders with a least element and finite ranges in ℋ. GitHub searches included `AntisymmetricImage ExactRange`, `Polonsky solvability Below`, `unsolvables antisymmetry lambda`, `RangeH.Frontier.Below` and `range property Polonsky Lean` with up to eight hits per query. No independent resolution was identified. Indexing and access limits still apply. Priority for the order results and the comparison reductions is unconfirmed.
