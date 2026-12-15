# Program notes for the Lean verification

Read the [verification paper](paper/TLCA3.pdf) for the mathematical proof and the [working paper](paper/FinitePatterns.pdf#page=7) for the examples without joins and [without meets](paper/FinitePatterns.pdf#page=9). This note collects implementation details for readers of the Lean modules. The [earlier full Markdown exposition](https://github.com/mhenglein/TLCA-3-range-property-h/blob/9c3b5644f50634420b5b8880ad0e26691b51eae9/Proof.md) is preserved in the project history.

## The controller in compact form

In the reconstruction of [Polonsky’s proof](https://doi.org/10.2178/jsl.7704080), each state contains a pair of successor states and a pair of actions. The initial state is built from index zero, the one-variable term `x` and an empty watch list. Write `[a,b]` for a Church pair, `P₀` and `P₁` for its projections. The driver is

```text
R = λr s x.[r r (s P₀ P₀) (s P₁ P₀ x), r r (s P₀ P₁) (s P₁ P₁ x)]
```

A binder `λ[r,t].M` abbreviates a single argument whose projections supply `r` and `t`. The tag `P₀` selects the false alternative and `P₁` selects the true one. Unused branches need never finish.

```text
loop p       = (λr u.p [r r,u]) (λr u.p [r r,u])
scan         = loop (λ[r,t]. (head? t) (r (pass t)) [size t,action (size t)])
search c     = scan (challenge c)
successors r c = [r (left c), r (right [c,search c P₀])]
actions c    = [λx.x I, search c P₁]
state        = loop (λ[r,c]. (alarm c) [successors r c,actions c] Ω)
s_root       = state (code of the initial configuration)
Ξ            = R R s_root
```

Here `t` is quoted syntax and `c` is a coded configuration. The two predicates examine finite syntax only. The function `action` uses a coded $k$ to apply the original test $B_k$ to an actual argument. That test appends $D_k$, then $k$ copies of Ω and $k$ copies of $I$. The function `right` uses the same $k$ to extend the quoted term in the configuration. These are distinct uses of the same test. In particular, a false answer from `head?` causes another round of search. It never certifies divergence.

## How the modified classifier differs

For the [three-element counterexample](extension/NoLattice.lean), keep the scanner and the driver. Let `Q k` perform two copies of the block `X ↦ X Dₙ Ω … Ω`, with `n = k + 1` copies of Ω and `Dₙ` discarding its first `n` arguments before returning `I`. Replace the actions by

```text
z            = search c
actions c    = [Q 0, (z P₁ I) (Q (z P₀))]
```

The old action applied to `I` forces the search. It returns `I` modulo ℋ on success and is unsolvable on failure. The corresponding stored syntax now uses `Q 0` on the left and `Q k` on the right. Both halves of the update matter. See [the compilation proof](extension/Spaced.lean).

## Where the seven outputs come from

The [four queries](extension/MeetExample.lean) are ordinary applications. They use no comparison or case split on the output of `P`. Write `D = λu.I`.

```text
L X = X Ω I
R X = X D Ω
G X = ⟨P (X I (L X)), P (X (R X) D Ω), P (X I Ω), P (X Ω D Ω)⟩
```

[MeetShift](extension/MeetShift.lean) gives the reason one of the last two tests must pass whenever both first tests pass. [NoMeets](extension/NoMeets.lean) connects the four labels to the order on actual outputs. The six rounds of complete development in `witnessReductions` check the 28 entries for seven specific inputs. Exhaustion uses `exhaust` on an arbitrary closed input, without a bound on evaluation.

## Marked arguments and the five-value construction

Let `T₁, …, Tₘ` be closed tags. The term supplied to the new guarded program Γ is `F_X = λz. X ⟨z T₁, …, z Tₘ⟩`. Use `z` fresh. The Church tuple projections give all the marks `λz.z Tᵢ`. Input Ω gives the separate least payload Ω. The final outputs apply Γ to these payloads.

```text
Wₙ(U) = λa₁ … aₙ y. y U
Sₙ(F) = λz. F (λt. Wₙ(z t)) Ω … Ω I
probe k F = Sₖ₊₁ (Sₖ₊₁ F)
```

There are `n` copies of Ω in `Sₙ`. The left branch uses `probe 0`. The right uses `probe k` after finding a head normal form of weight `k`. [MarkCode](extension/MarkCode.lean) builds the runtime and syntax programs. [MarkStep](extension/MarkStep.lean) shows that a step delays each marked variable without changing its data. [MarkArity](extension/MarkArity.lean) and [MarkCapture](extension/MarkCapture.lean) show why the two steps suffice. [MarkDriver](extension/MarkDriver.lean) applies the search to the marked package.

For the five points, a tag records the points below its index as a tuple of `I` and Ω. The [order proof](extension/MarkOrder.lean) shows that the programs preserve and reflect comparison. See the [diagram and proof of the minimum](paper/FinitePatterns.pdf#page=2).

## Mutual comparison

**Open.** Suppose `A ≼ B` and `B ≼ A`. Do we have `A =ℋ B`? Using mutual comparison as equality would change the problem. The [formal statements](checks/Comparison.lean) retain all closed inputs and count distinct ℋ-classes. In [the paper](paper/FinitePatterns.pdf#page=13), the symbol ∼ denotes mutual comparison. In the [companion](paper/TLCA3.pdf#page=5), it denotes the two-sided structural relation.

| Relation | Certificate after reducing each side by ordinary β |
| --- | --- |
| [`H`](RangeH/Theory.lean) | [`Twin`](RangeH/Generic.lean) matches constructors and permits erasing a pair of unsolvable subterms. |
| [`Below`](extension/OrderedRanges.lean) | `Approx` matches constructors and permits any term opposite an unsolvable on the left. |

### The remaining operator test

Write X ⊑₀ Y for structural comparison. It can replace unsolvable subterms of X by arbitrary terms. A [root event](paper/FinitePatterns.pdf#page=25) exposes a lambda in operator position and contracts the outer application once. Use the following conventions in [Theorem 6.50](paper/FinitePatterns.pdf#page=44).

| Symbol | Meaning |
| --- | --- |
| R | Contract (λx.λy.B) A anywhere. The open body must start with a lambda. |
| K[T] | λk.T for fresh k |
| L(T) | K[T] I |
| Trim | One parallel step removing selected L(P I) → P I. The removals can be nested. |

Start with operators G ⊑₀ C ⊑₀ H. Each endpoint is an application to a delay K[T], and G I is solvable. Suppose A trims to G and B trims to H. Before trimming, neither A ⊑₀ B nor B ⊑₀ A holds. Require one more fact, allowing A and B to swap roles in the following display.

```text
F →R* K[Lⁿ(A I)]       F →R* B       n ≥ 0
```

**Does G I =ℋ C I follow in every such case?** The [operator criterion](extension/MarkerCriterion.lean) proves this equivalent to the original question. Operators can be open. Applying F to I produces n+1 layers on one side. It already gives G I =ℋ H I. The middle application is the only missing equality. The [worked example](extension/OffsetExample.lean) meets every hypothesis, with proper structural enlargements at both steps, yet all three applications reduce to I.

Here is why the test suffices. [Encode](extension/Thunks.lean) a variable as x I, an abstraction as λx.K[encoded body] and an application as the encoded function applied first to K[encoded argument] and then to I. The translation [preserves and reflects both relations](extension/ThunkComparison.lean). Every ordinary β-reduction [lifts](extension/ThunkTrim.lean) to R followed by a trim. Start with a closed fork from a common term and carry the intermediate term through this encoding.

Descend through matching applications and abstractions. When both trims remove a layer at the root, take one root event on the common source. The [projection lemma](extension/ProjectRuns.lean) keeps the remaining reductions in R. When only one trim removes a root layer, the common source splits into an operator F and an argument reducing to I. The [shape of the encoding](extension/MarkerSites.lean) forces an interval of calls at I, as above. If A and B are already comparable, [Theorem 6.48](paper/FinitePatterns.pdf#page=42) gives agreement after the outer removals. Trimming below them does not affect complete development.

More generally, after R on each path we may perform arbitrary runs at corresponding disjoint positions. The lengths may differ. [Further descent](extension/FinalRuns.lean) is justified after matched events or two completed runs. A separate [identity argument](extension/BypassAgreement.lean) allows R and I A → A to mix throughout a path. Each whole path may independently use this mixture or the open-body test described below.

### The one-pass question

Write X ⊑₀ Y for structural comparison (`Approx`) and D for one complete development. It contracts the redexes present at the start, including nested ones. Let E(M) = λk.M k for fresh k. Use these two ordinary β moves in any context.

```text
E(λx.E(B))         →  λx.E(B)
(λx.E(B)) E(A)     →  E(B[x := E(A)])
```

The first contracts under k. Both contractions immediately return an abstraction. Write →G for any finite sequence of the moves. [Theorem 6.45](paper/FinitePatterns.pdf#page=40) and [the checked statements](extension/GrowthAgreement.lean) separate two cases.

| Starting data | Proved | Equivalent to the full open problem on closed terms |
| --- | --- | --- |
| S →G T and S →G U | T ⊑₀ Y ⊑₀ U implies T =ℋ Y | DT ⊑₀ Y ⊑₀ DU implies DT =ℋ Y |
| X ⊑₀ Y ⊑₀ Z, X →G T and Z →G U | T = U implies X =ℋ Y | DT = DU implies X =ℋ Y |

In the first row the two endpoints already equal S in ℋ. It is **the intermediate Y** that needs a proof. In the second row the hypothesis on the right asks for literal equality up to bound names after development. This equality already joins X and Z.

To see why so few moves suffice, [wrap every node](extension/WrappedTerms.lean) in E. The resulting syntax [decodes through arbitrary β-reductions](extension/DecodeBeta.lean). A genuine abstraction has a lambda body. A wrapper has an application body. Every ordinary application in the grammar has a lambda argument. These features let us recover a structural comparison at every live node and treat unsolvable subterms by the appropriate erasure rule. [Both ℋ and the order are preserved and reflected](extension/WrappedComparison.lean) without an η equation.

Each original β-reduction can be [simulated](extension/PositiveWrappers.lean) by →G, keeping at least one wrapper on every node, followed by one parallel step deleting extra wrappers. The latter step [does not change the result of D](extension/WrappedPass.lean). Apply this simulation to both paths out of the common source in the [certificate diagram](extension/Comparison.lean) and use the developed encoding of Y in the middle. For the second row simulate the two paths to the common target instead. [On structurally comparable terms](extension/WrappedStages.lean) encoding preserves the exact stages of two-sided agreement. On arbitrary terms an extra pass can be necessary.

Why does comparison before D suffice? Consider X ⊑₀ Y, X →* U, Y →* V, V ⊑₀ U. [Theorem 6.44](paper/FinitePatterns.pdf#page=39) tests every step (λx.B) A on **both paths**. Substitute for outside variables, leaving x bound. For every instance with solvable contractum require an immediate abstraction or a body L N where L cannot reduce to a lambda while x is still a variable. This allows every body x N₁ … Nₖ with k positive.

On a solvable application F A count how often one can reduce F to λx.L N of the second kind and continue on (L N)[x := A]. Take the largest count. It [stays the same](extension/OpenCalls.lean) under componentwise comparison. [Failure would force](extension/FirstCrossing.lean) a diagram in which one reduction contracts at the root and the other splits into its children. This compares the two ends of the crossing componentwise, yet a [permitted crossing](extension/CallDecrease.lean) between applications strictly lowers the count. Hence there is agreement at a common stage on each compared pair. In a failed diagram [at least one step](extension/CallInstances.lean) in every pair of lists would admit an instance violating decrease after outside substitution and reductions of its components.

The final wrapper removals can escape this test. In E(E(M)) the inner application is (λx.M x) k. With M = λu.I the contractum is solvable, yet the open operator M is already a lambda. Applying the earlier proof to the combined sequence would need a new argument.

### One erasure

The [fixed-input test](extension/FixedInputs.lean) asks whether F I ≼ F Ω forces F I =ℋ F Ω for every closed F. There is no restriction on its range. The other direction of comparison always holds. Here is a precise location for the difference between the two terms.

Translate T to T* by replacing each abstraction λx.U by w (λx.U*) with w fresh. Translate variables and applications homomorphically. Write J = λf.f I and A = λw.T*. Then

```text
P_T = (λa.(a J)(a I)) A   →β   Q_T = (A J)(A I)   →*   T .
```

The [proof](extension/OneRedex.lean) uses the first copy to check the whole code and the second to run it. A is normal. In the check, J supplies I for each bound variable, so applications demand both parts. Erasing any part of the code before substitution breaks the check. In fact P_T has one redex and every solvable pruning is P_T itself.

**Next decisive question.** Take T = F I. In the second copy of A erase the final bound-variable leaf, changing λw.F* (w I) to B = λw.F* (w (λz.Ω)). Put M = (A J)(B I). Can Q_T ≼ M hold with Q_T ≠ℋ M? We have M ⊑₀ Q_T and M →* F (λz.Ω) =ℋ F Ω. A yes is exactly a failure of the fixed-input test. See [Theorem 6.22](paper/FinitePatterns.pdf#page=24).

There is a [separate finite-range test](extension/TwoProbes.lean). For any one size n ≥ 3, it suffices to compare P_T (λx y.x) and P_T (λx y.y) **both ways** for every closed T for which P_T has n values. Indeed to compare F X and F Y put T = λu.F (u X Y). Every closed input gives an output of F, and every closed Z can be supplied to F by taking u = λs t.Z. This preserves the whole image. Each of the two applications has at most two solvable prunings up to two-sided erasure, even allowing open prunings.

### Copying in an arbitrary context

Call U a pruning of T if U ⊑₀ T. Say that **T is protected** if every pruning U for which T ≼ U satisfies T =ℋ U. This quantifies over all prunings, including open ones. It concerns a particular term, so replacing T by an ℋ-equal term needs justification.

Write ⟨X,Y⟩ = λk.k X Y with k fresh and δ = λz.⟨z,z⟩. Take X ⊑₀ A and Y ⊑₀ A. Fix a one-hole context C, which may bind variables at the hole.

```text
S = C[δ A]      →β      T = C[⟨A,A⟩]
                         ↑ ⊑₀
                        M = C[⟨X,Y⟩]
```

Can S be protected while T ≼ M and T ≠ℋ M? By [Theorems 6.14 and 6.15](paper/FinitePatterns.pdf#page=20) a yes gives a strict pair, and any strict pair anywhere forces a yes with the following restrictions.

- S, T and M are closed. X and Y are solvable and ℋ-distinct. A is their [least common enlargement](extension/Boundary.lean) for ⊑₀. It retains the union of their surviving syntax. This asserts no join in the range order.
- Any further pruning U ⊑₀ M with T ≼ U either matches M up to two-sided erasure or equals T in ℋ. Choose a failing pruning of minimum live size, then retain its surrounding context on both sides. [The proof](extension/Mixed.lean) transfers protection to the pruned context with the smaller shared argument.

The [factorization](extension/Factor.lean) expresses every finite β-reduction using expansions, contractions that use the argument at most once, and copies by δ. [Protection](extension/Protection.lean) survives the first two moves. If it also survives copying, choose a minimum-live-size pruning P of any A with A ≼ P. Then P and all its reducts are protected. For B mutually comparable with A, a comparison certificate from B to P puts a reduct of B below a reduct of P structurally. The reverse comparison gives B =ℋ P by protection. The same argument gives A =ℋ P.

[Prunings lift](extension/Pruning.lean) through duplication if every solvable pruning of the argument equals it in ℋ. For δ alone this condition is necessary. With A = ⟨I,I⟩, one copy can be pruned to ⟨Ω,I⟩ while the other remains A. No pruning of δ A represents that mixed pair, because any two solvable projections before duplication must reduce to the very same argument. [This example](extension/CopyGap.lean) refutes unrestricted lifting. It does **not** refute antisymmetry.

[Transport](extension/Transport.lean) allows β-reduction, structural enlargement within an ℋ-class, and reverse contractions satisfying the lifting condition or using the argument at most once, under all contexts. It matches prunings again by transport. In X ⊑₀ Y ⊑₀ Z, a transport path from Z to X gives equality. Pull Y back to a pruning of X. This yields a new interval ending at Y, with a strictly smaller top unless Y already matches Z. In a strict pair A,B the [loss of transport](extension/CopyRate.lean) would recur within a fixed number c of complete developments. Write D for complete development. For every n and every further reduct W of Dⁿ⁺ᶜ A there is no transport path from W to a pruning of Dⁿ A.

### What simultaneous development detects

Write D for one complete development. Two terms agree at a common stage if some Dⁿ applied to both gives matching live syntax. This [implies ℋ-equality](extension/Support.lean). The general converse fails. In the [binary tree example](extension/BinaryTree.lean) one term starts one level ahead of the other and stays there. **The case of a pruning and its original term remains open.** A positive answer in this case would solve the question by developing every term of the structural interval together.

For each T there is a least pruning K(T) agreeing with T at a common stage. To see this, intersect two prunings that agree with T in this way. The structural intersection survives complete development, so it also agrees with T. Choose a pruning of minimum live size to obtain the least one. For prunings of a common term, agreement at a common stage is equivalent to matching least prunings up to two-sided erasure.

- [One fixed sequence of redex choices](extension/Plans.lean) preserves and reflects the structural order of these least prunings. The proof completes two [paired reductions](extension/Paired.lean) in parallel. Independent sequences of choices need separate justification.
- In the local question, [S, M, A, X and Y](extension/CopySupport.lean) must already be their own least prunings up to two-sided erasure. We have no such claim for T. The proof is in [Theorem 6.18](paper/FinitePatterns.pdf#page=22).
- For an open template and an input B, prune the template before substituting B. Among prunings that give agreement at a common stage after substitution, the [least one](extension/Demand.lean) is monotone in B under ≼. Thus mutually comparable inputs require the same part of every template up to two-sided erasure. These tests alone cannot recover equality. The [embedding in Example 6.20](paper/FinitePatterns.pdf#page=23) takes each X to B_X = (λz k.k (L L z)) X, with L = λs z k.k (s s z). All B_X give identical test results, even at each fixed stage. Yet a [finite certificate](extension/Register.lean) for B_X and B_Y must compare X and Y at the same exposed depth. In particular B_Ω ≼ B_I and B_I ≰ B_Ω.

There is also a numerical consequence. Let h(T) count the most steps in a chain of prunings ending at T, where adjacent terms never agree at a common stage. It is bounded by live size and increases weakly under β-reduction by the fixed-choice result. A certificate A →* X ⊑₀ Y ←* B gives some c with Y →* Dᶜ B. Develop the two reductions and the structural comparison n times. Then h(Dⁿ A) ≤ h(Dⁿ⁺ᶜ B), strictly if A ≠ℋ B since one can append the structural step. Thus for a strict mutual pair [some fixed c > 0 gives a gain of at least two](extension/SupportHeight.lean) between every stage n and every reduct of stage n+c. The definition of h gives no decision procedure.

### Tracking the two reductions through head evaluation

In F X expose the leading abstraction of F by weak head reduction and contract the application to X. This counts as **one root event**, regardless of how much happened inside F. Thus (I I) I takes one event to reach I, and I (I I) takes two. A run counts successive root events. To reach a new starting point one may take root events or move to immediate subterms, including under lambdas.

[Theorem 6.24](paper/FinitePatterns.pdf#page=25) and [`strictWitness`](extension/ClockDescent.lean) give a necessary condition for a counterexample. Choose reducts X ⊑₀ Y witnessing one comparison. From these **fixed** terms one must be able to reach pairs A ⊑₀ B with B ≼ A and A ≠ℋ B, both solvable and both admitting arbitrarily long finite runs as the pair varies. If runs from solvable points inside X have a uniform bound, X and Y even agree at a common stage.

In a reverse certificate Y →* V ⊑₀ U ←* X, each reduction can delete different events. [Projection](extension/EventProjection.lean) shows that all deleted events have bounded rank. A rank has two coordinates, and each abstraction chooses which to increment. Initially give corresponding live nodes of X and Y the same labels. After the reductions compare the surviving labels in V and U. If the first coordinate never decreases and the second never increases from V to U, with the same coordinate choices at matched binders, [Theorem 6.26](paper/FinitePatterns.pdf#page=27) proves agreement at a common stage for both X and Y and for V and U. In this case an abstraction can also use the same rule on both sides, incrementing the second coordinate when it is positive and the first otherwise. This is a sufficient condition. [The counting proof](extension/EventAlignment.lean) also tolerates bounded discrepancies when run lengths are bounded. Neither extra assumption has been established in general.

An example separates this obstruction from growth of the unfinished part. Let G = λs z.h (s s (h z)), B = λz.h (G G (h z)) and T = λh.B h. In every reduct after n complete developments the largest unfinished part has at least 2n+2 live nodes. Still, [every term mutually comparable with T equals it in ℋ](extension/OneTurn.lean). Before binding h, each abstraction body is another lambda or has a head variable free in the whole term. The property persists under reduction and taking subterms, so a run takes at most one event. Binding h preserves the conclusion.

### A path through longer and longer runs

Call two different ℋ-classes that compare both ways a **tie**. [Theorem 6.42](paper/FinitePatterns.pdf#page=36) starts from any representative of either class. Complete its run. Starting from that endpoint, one can descend to a term that again has a tie and permits a selection of more events than the entire previous run, by any prescribed margin. [This can be repeated indefinitely](extension/NestedRuns.lean) along one path. Each individual run ends.

At the selected positions read the applications F A **before** firing. Read in chronological or reverse order. For every earlier and later entry F A and G B in this list we require F ≼ G and A ≼ B. No selected operator equals I in ℋ. For an initial structural comparison X ⊑₀ Y between tied classes, [the paired version](extension/ForkRuns.lean) gives shared positions in two runs after descent. Applications alternate from the lower term to the upper term at the same index and back to the lower term at the next index, always comparing components separately. Every lower application differs in ℋ from every upper one.

To see where the order comes from, match the surviving events of the two reductions by position. If a high event stays aligned, we can split both reductions there and descend. Otherwise follow the shift. [Monotonicity](extension/Shifts.lean) prevents reversal, and [the rank bound](extension/Drift.lean) ensures enough surviving events for a long chain. An [identity call](extension/IdentityRuns.lean) can be skipped by descending to its argument. With a common source, track the intermediate term of the structural interval as well. Its inequality in ℋ survives at the cuts, ensuring that the selected descendant has a tie.

A [pair of examples](extension/RunExamples.lean) shows the limit of the test. The same ℋ-class has one representative with at most one selectable event per run and another with arbitrarily long selections. The latter selections occur on finite stacks of erasing applications, whose operators all equal λu.I in ℋ. Finding long selections in a single term therefore cannot establish a tie.

### The middle call

[Theorem 6.52](paper/FinitePatterns.pdf#page=45) gives a [stronger test](extension/ActiveCriterion.lean) that can also skip erasing calls when the cost of exposing the binder is low. Choose any k ≥ 1 and any representative of a class with a tie. Some descendant with a tie has an ordered selection of 2k+1 calls, still excluding I. Look at the call F A in the middle. Run F to its leading lambda λx.B. Either x occurs free in B or **every** selected operator takes at least one root event to expose its lambda. This selection can be made repeatedly on a single path. Failure of the test anywhere in the class rules out a tie.

To skip an unused binder, count its contraction as descent into the body of the operator, renumbering free variables. When the cost of exposing the lambda is too high for this, track a high event **inside F** through both projections. At each link the height difference is bounded in both directions. Start high enough to follow k links each way. The chosen call now has k selected neighbours on either side, and in this case all their operators have work left. The [old erasing generator](extension/UnusedTowers.lean) fails the new test. Only its last call can have either property.

[Two closed examples](extension/GrowingSelection.lean) show why even a single nested path with arbitrarily fast growth of selection lengths is inconclusive. With K[T] = λu.T for fresh u, the two calls (λx.K[T] x) I and (K[K[T]] I) I each return T. The first contains x and later erases it. The second exposes a binder by an operator step. In the examples, the corresponding calls repeat in rows of increasing length. Within each row their operators all agree in ℋ. In both examples [every row reduces to the same program without a tie](extension/GrowingLimit.lean).

### When replacing an argument makes a difference

A call F A [requires its argument](extension/CallDemand.lean) here when F differs from I in ℋ and no common number of complete developments makes F Ω and F A match up to two-sided erasure. The test concerns simultaneous agreement. Inferring ℋ-inequality from the second condition would assume a step that remains open.

[Theorem 6.55](paper/FinitePatterns.pdf#page=48) strengthens the ordered selection above. From the middle to the end in comparison order, each selected event contains a call requiring its argument. All these calls can be chosen at a single depth. At zero take the application itself. At each further level choose an event in the run exposing the preceding operator. In the [paired result](extension/DemandCriterion.lean) the inner calls alternate in componentwise order too. Internal event numbers may vary. Also, no structural enlargement of the middle call can return a proper subterm in the following sense. Replace an occurrence by a fresh variable, choosing one that refers to no intervening binder. The result cannot reduce to the bare variable.

To follow only the parts that matter, retain the enclosing context in the failed comparison. Keep a common pruning of the actual term and a second term used to prove termination. The pruning must agree with the actual term at a common stage when placed back in that context. [Advancing the second term](extension/DiscardDemand.lean) permits skipping dispensable arguments even when exposing the binder takes several steps. The [hole test](extension/BareReturn.lean) permits jumping to a proper descendant.

The [two growing examples](extension/GrowingDemand.lean) above now have at most one eligible position per run. Yet [Example 6.56](paper/FinitePatterns.pdf#page=50) passes the stronger tests along a single path. In a row of calls with the same argument, the operators all reduce to λb k.k b. Applying each output to I recovers the argument. Even the [paired selections](extension/MaskedRows.lean) work with two identical rows. The [closed starting term has no tie](extension/EtaRowsLimit.lean). What is missing from these rows is precisely the inequality in ℋ between the two sides.

### When the argument passes through

[Theorem 6.58](paper/FinitePatterns.pdf#page=51) tests the middle call against its one selected neighbour later in time. Suppose there are h root events between their positions. Give the middle operator a fresh z. If after h events the result is R z, the argument passes through. R may still use z. [The labelled test](extension/ForwardArgument.lean) shows how to use the projection at the later call for the argument of the earlier call. The only change to the argument is a possible increase in its root label.

In the [single-term selection](extension/ForwardCriterion.lean), the interval in ≼ between the two operators in comparison order must then contain two different ℋ-classes. If R omits z, the two operators are β-convertible, so [the middle operator itself has a tie](extension/ForwardTransfer.lean). When R uses z, [Example 6.59](paper/FinitePatterns.pdf#page=52) shows that even strictly ordered operators can occur in two consecutive calls that require their arguments. In the paired selection the two middle operators must differ in ℋ. A reverse comparison between them follows with the additional hypotheses in the theorem.

This [excludes Example 6.56](extension/EtaForward.lean) at radius one. It includes terms found by descending under binders, where an operator can be an iterated expansion of a free variable. The proof leaves open whether a strict witness can continually change the argument or preserve it while varying the operator interval.

### What if the later argument reduces back to the earlier one?

[Theorem 6.61](paper/FinitePatterns.pdf#page=53) uses a different selection of k+1 calls. Start at the earliest selected call F A. Take h to be the gap to the next one **in time**. If F z reaches R D in exactly h events with z fresh and D →* z, the later argument reduces back to A. This includes I z, I (I z) and arbitrary finite delays of the variable. It does not require that R omit z.

- For a [single term](extension/SentCriterion.lean), the interval in comparison order between the two operators must contain at least two ℋ-classes. If R is ℋ-equal to a term omitting z, [F itself has a tie](extension/SentTransfer.lean).
- For a [pair](extension/SentEdge.lean), this lower-row test forces the operators at the earliest selected position to be unequal in ℋ. The [direct lambda exclusion](extension/BodyCut.lean) uses a narrower test. If F is syntactically an abstraction, a literal return R z with z absent from R is impossible on the lower row in increasing time or on the upper row in decreasing time. The single-term selection excludes it in both directions.

One projection can [skip an initial sequence](extension/RunWindow.lean). The other still retains every event above the threshold. If the first match lies earlier, [reverse the direction](extension/LaterShift.lean) and follow the matches towards later events. Demand still propagates in comparison order, so in decreasing time the theorem guarantees a required call only at the earliest position.

[Example 6.62](paper/FinitePatterns.pdf#page=55) wraps each input in I before passing it on. The [same closed term](extension/PaddedTest.lean) fails the earlier bound for every radius and satisfies the new bound with just two calls. It reduces to the earlier unpadded seed, where the centred bound holds. These are conditions on representatives.

### What happens under a binder?

[Theorem 6.67](paper/FinitePatterns.pdf#page=56) handles the delayed return, including D = I z. If the later operator R omits z syntactically, every selected operator must itself take an event to expose its lambda. The required calls from the earliest index onward in comparison order can be taken at strictly positive depth. In particular a direct lambda is impossible on the tested side.

Keep each original term next to its [substituted copy](extension/Veil.lean). The two substitutions may differ. Each entry must reduce back to its own variable. Extend the substitutions under binders and use the [open body](extension/VeiledBody.lean) before putting the actual argument back. This avoids having to remove every inserted copy of D by a bounded number of root events.

This sharpens the local conclusion. It leaves the [existence test at a fixed length](extension/PureBounds.lean) unchanged when one may descend further inside the term. Even testing every reduct is insufficient. [Example 6.69](paper/FinitePatterns.pdf#page=59) is a closed term without a tie, yet every finite β-reduct admits selections of unbounded length somewhere inside it. Its displayed rows pass the return tests but have normalizable components, so they fail the next test.

### Two applications on a single run

[Theorem 6.64](paper/FinitePatterns.pdf#page=55) gives an equivalence. Choose two solvable applications P and Q just before different events of one deterministic run. Keep the applications intact and reduce their operators and arguments separately to obtain B and A. If B ⊑₀ Z ⊑₀ A and Z has a next event, must P =ℋ Z?

P and Q already agree by β-conversion. The issue is the value of **Z**. A negative answer gives a tie immediately. Conversely [one unequal intermediate source](extension/VeiledChart.lean) supplies such a Z at every successive pair of selected calls. The intermediate positions occur in the same time order and no later than either matching position. In arbitrarily long selections this forces [long blocks of solvable operators or arguments without normal forms](extension/LongColumn.lean).

[Theorem 6.70](paper/FinitePatterns.pdf#page=60) separates one event from two. Assume both operators are β-normal and differ from I in ℋ. If the calls are consecutive in time, the earlier argument must be the later operator. Separate reductions therefore leave the earlier call unchanged. It has one more event left than the later call. Reducing the latter cannot raise its count, while the structural comparison would force equal counts. This [rules out the diagram](extension/AdjacentGap.lean).

At distance two, fix the same operator D = λx.x I throughout. The [fixed operator test](extension/FixedOperator.lean) is equivalent to antisymmetry, even for closed arguments and either time direction taken alone. [One pair of closed terms](extension/DoubleRows.lean) would suffice to repeat the test at every positive length with both orders simultaneously. Applying the resulting calls to I decodes the inputs. [With normalizable operators](extension/RepackedRepeat.lean) even consecutive positions suffice. These constructions wrap the original input. The proof that a tie forces selections **inside** every representative is a separate result.

**Why exclude the identity?** Here is a short informal check. From a failure take closed X and M with X →* L, X →* R, L ⊑₀ M ⊑₀ R and X ≠ℋ M, as in Theorem 6.4. Both are solvable. The consecutive calls I (I X) and I X admit the middle I M. Reduce their arguments to L and R respectively. Thus allowing two identity operators restores the full question at distance one. These calls fail the nonidentity condition and replacing X by a fresh variable makes them return it.

There is also a shorter informal version of the two-event test if one drops the hole test. Write K(T) = λu.T with u fresh. Put A = K(D (K(X))) and B = K(X). Then D A reaches A I and then D B. Even A →* B holds. Reduce the arguments to K(L) and K(R) to insert D (K(M)). The initial and intermediate calls reduce to X and M respectively. The initial call requires its argument since D Ω is unsolvable. Replacing the entire body of A by a fresh hole variable makes D A return that variable, so this construction cannot by itself supply the stronger selections.

**Hole test for the repeated two-event rows (informal).** In [Theorem 6.72](paper/FinitePatterns.pdf#page=61), expand a selected call with payload T as

```text
D (λr₁. D (λr₂. … D (λrₖ c. c (rₖ (… (r₁ T)))) … ))
```

Here k ≥ 1. Outside T every displayed subterm is solvable. Structural enlargement therefore preserves this shape, even if the replacement for T uses surrounding binders. The body of each rⱼ uses rⱼ, so the whole body cannot be replaced by a fresh hole. Replacing a D or its entire argument leaves the hole variable applied to an argument. Within D = λx.x I the only eligible proper occurrence is I, and changing that input still exposes the final lambda. Any deeper change under this final lambda preserves it. Confluence excludes reduction to the bare variable in all cases. This observation about holes is separate from the Lean checks of the two-event intervals and decoding.

**Open.** Take closed A, B, Z such that D A, D B and D Z are solvable and D A reaches D B in exactly two root events. Suppose A →* L and B →* R with L ⊑₀ Z ⊑₀ R. Must D A =ℋ D Z? This and the [single deletion](extension/OneRedex.lean) remain equivalent to the full question.

### Following the original redexes

[Theorem 6.28](paper/FinitePatterns.pdf#page=28) gives a test on any particular diagram X ⊑₀ Y, X →* U, Y →* V, V ⊑₀ U. Name the original redexes by their addresses. Keep the name on each surviving copy. Leave newly formed redexes unnamed. Let P and Q collect names used on the way to U and V respectively. At each live position where a named redex in V faces one in U, draw an edge **from the name in V to the name in U**. Liveness requires solvability all the way down to both redexes.

If no path leads from P to Q, mark the names reachable from P, including P itself. The two [rank coordinates](extension/RedexColour.lean) now separate the marked and unmarked contractions, and the [path argument](extension/RedexPath.lean) gives simultaneous agreement at both ends. For [two reductions from the same source](extension/RedexOrigin.lean), every term structurally between the endpoints then equals them in ℋ. A path of [any positive length](extension/RedexLadder.lean) can occur even when one complete pass gives I on both sides. Whether a failure can persist under every paired continuation is open.

### What survives a complete run

[Theorem 6.31](paper/FinitePatterns.pdf#page=29) tests either reduction in the same diagram. Start with a reduction T →* W. If T is solvable, [run both terms](extension/CompleteRuns.lean) through all their root events. Each such move costs the difference in the two lengths, which is nonnegative. When the lengths agree we may instead descend through a common constructor for free. A path stops after finitely many moves. Its total cost is called the loss.

A failed agreement at either end of the diagram forces [unbounded loss](extension/RunLoss.lean) on **both** reductions. When the lengths agree, split both reductions and descend where the failure persists. These descents strictly decrease the size of the source. When the lengths differ, take the complete runs. This preserves the failure and incurs a positive cost on both sides. Loss factors additively through each intermediate reduct along the chosen path. Thus **in every decomposition** of each reduction into ordinary steps, one [fixed step in its context](extension/Captured.lean) must itself admit arbitrarily large finite losses.

For a single step follow the path to the redex. Count only the binders after the first move into an argument. [Theorem 6.32](paper/FinitePatterns.pdf#page=29) bounds the loss by one if the isolated contractum can shed dependence on all those binders after zero or more root events. In particular, this covers [weak reduction](extension/WeakSteps.lean) as defined by Çağman and Hindley. For this sufficient condition only one reduction must pass the test at every step. A different result applies if **both** reductions operate on disjoint subterms with bounded loss after removing the context around each. In particular, two single contractions giving comparable results from a common source always give simultaneous agreement, even when their positions are nested.

The [closed example](extension/Recurring.lean) has two distinct single contractions. In each case the source takes four root events to reach a guarded copy of itself, and the result takes three to reach the corresponding copy. This repeats at every depth, yet one complete development identifies the two results.

### What a single contraction can prove

Keep the diagram X ⊑₀ Y, X →* U, Y →* V, V ⊑₀ U. Agreement means simultaneous erasure matches after some number of complete passes on X and Y, and likewise on V and U. The two numbers may differ. In a failed diagram, **every decomposition of each reduction** into ordinary steps must [create a redex](extension/Creation.lean). The step responsible for creation may differ from the step of unbounded loss. A reduction has [zero loss on every path](extension/ZeroLoss.lean) exactly when its ends already match up to erasure on both sides.

Suppose one **whole** reduction contracts just (λx.B) A in context. [Theorem 6.34](paper/FinitePatterns.pdf#page=31) allows the other reduction to be arbitrary. Agreement follows if A is a variable or application, if [λx.B is closed and β-normal](extension/NormalTest.lean), or if [B is x D₁ … Dₘ](extension/HeadFeed.lean) with m positive and each Dᵢ either x or independent of x. In particular, the last test covers (λx.x x) A. See [Single](extension/Single.lean) for further necessary conditions on a failure.

The [proof](extension/RedexTest.lean) selects redexes whose operator lambdas receive label zero. Every other node receives one. On the single step these labels must be exactly those prescribed afresh at its result. On the other reduction a lower bound suffices. Selection must pass upwards through live matches when testing X → U, downwards when testing Y → V. This distinction lets the proof use equality to a closed normal operator in the first case and pruning of that operator in the second.

### When a contraction copies itself

Let E_A = λx k.k (x x) A with fresh x,k and write S_A = E_A E_A. Then S_A → ⟨S_A,A⟩. Selection preserved by outside substitution cannot select the original and miss the new copy. Yet [Theorem 6.38](paper/FinitePatterns.pdf#page=34) proves agreement if one path unfolds S_A any finite number of times, even in a context binding variables in A. The other path remains arbitrary.

Here is the general argument. Specify which redexes may be contracted. Permission must persist under internal reduction, outside substitution and pruning to a solvable redex. Count the most charged applications on a path in a term, discarding unsolvable subterms. Charge one except at variable-headed applications and permitted redexes immediately returning a lambda. Require the [depth of each permitted contractum](extension/Depth.lean) to be at most the larger depth of the body and argument. [Three kinds of contractions](extension/Offers.lean) can be mixed under one such rule.

If one path uses only permitted redexes, [commute it](extension/Restricted.lean) with a copy of the other. This reduces the problem to S ⊑₀ T with a common target Z. A [failed agreement](extension/Slide.lean) here would also give one with Z in place of T. Among failures of minimum upper depth, [exclude charged roots](extension/FreeRoot.lean) by minimizing complete run length. Then minimize the size of Z. For uncharged redexes the common target reveals whether both paths fired at the root, since a lambda cannot turn back into an application.

[Corollary 6.40](paper/FinitePatterns.pdf#page=36) gives a uniform obstruction. For a strict mutual pair A,B, some c > 0 works at every stage n and for every such rule. No reduct of Dⁿ⁺ᶜ A is structurally below any permitted reduct of Dⁿ A. Thus if permitted paths from A are cofinal among its reducts, A has no distinct mutually comparable partner. [Cofinality passes from A to S_A](extension/Cofinal.lean), covering in particular A = z z.

The [single deletion](extension/OneRedex.lean) is still open. Although P_T → Q_T in that test uses a closed normal operator, the return comparison from Q_T to its pruning need not use that step as an entire reduction. The unrestricted rule fails the depth bound. For B = x x and A = λs.s I both depths are zero, but A A is solvable and charged.

### Certificates and parallel steps

These rules apply under binders. The two inequalities can have different certificates. Confluence joins the two reductions from the middle term. [`sandwich`](extension/Comparison.lean) then copies those extensions to the outer terms. This gives

```text
A →* X →* W      A →* Z →* W      B →* Y
X ⊑₀ Y ⊑₀ Z
```

Here ⊑₀ is `Approx` and the arrows are finite β-reduction. The common reduct W relates X to Z. To finish we need a two-sided certificate relating X to Y.

[`intervalOfRed`](extension/HeadClocks.lean) settles the case of a β-reduction between the endpoints. On a solvable application the head cost is identical along structural comparison. A root contraction would strictly decrease that cost. We may also restrict to closed terms by abstracting all free variables and reflecting ℋ-equality through the binders.

Let D contract all redexes present at the start of a parallel step. For all closed X ⊑₀ Y ⊑₀ Z and all n, does `Z →* Dⁿ X` force `X =ℋ Y`? This [single-reduction test](extension/Rate.lean) is equivalent to the original question. If X reaches W in n parallel steps, completing those steps in reverse order takes W to Dⁿ X. Conversely, the test assumes a common reduct of the endpoints, so any failure gives a strict witness.

[Counting parallel steps](extension/Rounds.lean) sharpens that test. Write ⇒ᵐ for at most m parallel steps. Either diagram below is a return with counts (m,n).

```text
Z ⇒ᵐ U ⊑₀ Dⁿ X          Dⁿ Z ⊑₀ V ⇐ᵐ X
```

A return with `n = 0` or `m ≤ n` forces equality throughout the interval. In a shortest failure there would be a closed interval with **both** kinds of return, one with counts (i+j,i), the other with (i+j,j), for positive i,j. No simultaneous development of that interval could admit a shorter return, or even match the endpoints by two-sided erasure. [Theorem 6.10](paper/FinitePatterns.pdf#page=18) proves these necessary conditions. No such failure is known here.

A [checked family of examples](extension/ParallelPeak.lean) shows why a fixed cutoff on the stages cannot decide that minimality condition. For any h ≥ 3 both endpoints can come from one parallel step each and join in one more. Both returns with counts (2,1) exist. The first shorter return appears at stage h−1 and the first simultaneous two-sided match at h. Nevertheless every term above the lower endpoint in ⊑₀ reaches I after h+1 complete developments. [Example 6.12](paper/FinitePatterns.pdf#page=19) gives the construction. The syntax grows with h, so this leaves term-dependent bounds open.

Three other consequences help locate the problem.

- [`fixedInputs`](extension/FixedInputs.lean) realizes a comparison with a closed upper term at Ω and I. At every erasure replace the upper subterm T by `s T` for a single fresh variable s and abstract it. Testing the reverse comparison at I suffices for the whole question. The resulting program need not have finite range.
- [`imageH`](extension/Comparison.lean) recovers equality on tags by following a **two-sided** certificate along the live path. [`imageOrder`](extension/MarkOrder.lean) uses a directed certificate. Thus two ℋ-distinct mutually comparable tags would remain distinct and mutually comparable in a three-element range, strictly above the output at Ω. [`uniqueLeastSpectrum` and `sizeCriterion`](extension/Preorders.lean) extend this conditional construction by separating down-set membership and the identity of a point. They leave ties at the least point open.
- In a strict witness, each cone of reducts of either term would contain [arbitrarily large finite β-antichains](extension/Antichain.lean). In each cone one could also force the [largest unfinished component](extension/FrontierSize.lean) above any prescribed size for all later reducts. Strip binders and variable-headed spines and count [live nodes](extension/Obstruction.lean) in each remaining component. The [linear lower bound](extension/Rate.lean) gives some positive c such that after kc complete developments of A every further reduct has a component of live size at least 2k, for every positive k. The position may vary. The [binary tree example](extension/BinaryTree.lean) has unbounded total live size but bounded component size, so it has no distinct mutually comparable partner.

There is a further [restriction for missing meets](extension/MeetShape.lean). A pair lacking a meet has two incomparable common lower bounds. Take one maximal and the other outside its down-set. Together with the upper pair and a least output they give five points with the order of the diagram. If there are exactly five values, this accounts for them all. At six, if two classes compare both ways, omit one just for testing the meet law. Transitivity preserves every comparison needed for that test. The five remaining points form the diagram, and restoring the omitted class duplicates exactly one point. [`tiedMeetSpectrum`](extension/TiedMeets.lean) proves the conditional threshold of six for the two failures in the same image. The missing meet and the tie involve different pairs.

See [§6 of the order paper](paper/FinitePatterns.pdf#page=13) and [issue 1](https://github.com/mhenglein/TLCA-3-range-property-h/issues/1).

## Reading the original modules

- [Syntax and substitution](RangeH/Syntax.lean), [head evaluation](RangeH/Head.lean) and [applicative solvability](RangeH/Solvability.lean) connect the de Bruijn representation to the usual closed-input question. In the reverse direction of head convergence, the evaluation budget charges each contracted redex and counts each use of its argument. This accounts for duplication.
- [Programs](RangeH/Programs.lean) proves a compilation judgment `C u v` by providing a closed term taking every `u i` to `v i` by finite beta reduction. Its recursion principle assumes correctness only for smaller calls. [Data](RangeH/Data.lean), [Development](RangeH/Development.lean) and [Listing](RangeH/Listing.lean) implement the codes, complete development and enumeration of raw terms.
- [Search](RangeH/Search.lean) and [Delay](RangeH/Delay.lean) justify finding a head form and divergence on failure. [Control](RangeH/Control.lean) and [Wiring](RangeH/Wiring.lean) connect the live path to the program.
- [Theory](RangeH/Theory.lean), [Generic](RangeH/Generic.lean) and [Guard](RangeH/Guard.lean) give finite certificates for equality and the finite-prefix lemma. [Path](RangeH/Path.lean) proves that agreement at any stage suffices. It also proves `Trail.monotone` by preserving head convergence in the two runs at each depth.
- In [Example](RangeH/Example.lean), the first listing entry is a variable. Applying the identity exposes that variable of size one. The first action therefore tests `X (λu.I) Ω I`. The two projections are both solvable and give different answers. This distinguishes the classifier from a test of solvability.
- [Spectrum](RangeH/Spectrum.lean) realizes the thresholds by induction. To prepend a zero to the vector realized by `Y`, use `λz.z Y`. The first test puts Ω at the head. Each later one starts with `I Y` and continues with an old test.

[Contracts](checks/Contracts.lean) records the public statements. The [original Lean entry point](RangeH.lean) imports the modular development. Run `lake build RangeH` to check it incrementally.
