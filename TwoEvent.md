# The two-event question

Research handoff based on main `1234cf9`. The equality question is open.
This note concerns the order on the original ℋ-classes. Andrew Polonsky
solved TLCA Problem 3 about sizes of ranges.

## Handoff on 15 December 2026

No general proof or realizable strict example was obtained. For the
shortest route to the remaining implication, read the exact test,
the designated middle, the common threshold, the open arm and the
test at every join. The open formulation is equivalent by the
[fixed-input criterion](extension/FixedInputs.lean) and
[Switch.comparison](extension/TwoEventSwitch.lean). It keeps both
of the original classes intact. The [checks](checks/TwoEvent.lean)
spell out the hypotheses independently of the abbreviations.

## The exact test

See [Theorem 6.70](paper/FinitePatterns.tex#L4362),
[`FixedOperator.Test` and `criterion`](extension/FixedOperator.lean).
Write I = λx.x and D = λx.x I. A forward instance consists of

* closed A, B, Z with D A, D B and D Z solvable,
* D A ↝ A I ↝ D B in exactly two root events,
* A →* L and B →* R by ordinary β-reduction, with L ⊑₀ Z ⊑₀ R.

The required conclusion is D A =ℋ D Z. The backward version switches
A and B in the event condition alone. Each version separately is
equivalent to antisymmetry on all ℋ-classes, including those of open terms.
Solvability means head normalization. An event exposes the operator's
leading lambda by weak head evaluation and fires the outer application
once. The arrows →* include arbitrary internal reductions, also under
binders. Structural comparison ⊑₀ matches constructors recursively and
allows an unsolvable lower subterm to face any upper subterm. In a
two-sided match that upper subterm must also be unsolvable. Finite
reduction to a two-sided match characterizes equality in ℋ. Reduction to
a one-sided match characterizes ≼. Equating mutually comparable points
would assume the result.

## The exposed argument has a lambda

[`origin`, `unblocked`, `body`, `slices`](extension/TwoEventBody.lean)
give the following restrictions. The first event is forced. For the
second, expose A to λu.S. Since S[I/u] is literally D B, the only
possibilities are

    S = (λx.x q) T(u)       q ∈ {I,u}       B = T(I).

The argument T(u) reduces to a lambda **before** supplying I. This
uses just solvability of D A and comparison of A and B in either direction.
Indeed A reduces to λu.T(u) q. If T(u) is blocked, meaning it cannot
reduce to any lambda, every sequence of consecutive blocked calls
counted by [`Calls`](extension/OpenCalls.lean) at B I gives a sequence
one longer at A I. Such counts agree for these two solvable calls by
componentwise comparison. Taking the finite maximum is a contradiction.

Choose T(u) →* λv.W(u,v). The arguments then reduce to

    A →* λu.W(u,q)                 B →* λu.W(I,u).

Join each of these reductions with the given reduction on its side.
First follow the extension on the left through the interval, then join
on the right and follow back. The new middle is a reduct of Z. The left
lambda is solvable, so the middle and right retain the binder too. Thus
for the forward test

    W(u,q) →* X ⊑₀ U ⊑₀ Y ←* W(I,u)           Z →* λu.U.

The conclusion still needed is W(I,I) =ℋ U[I/u]. Before reducing the
two slices, supplying I makes them literally equal. Using that fact
after *different* reductions on the two sides is precisely the difficulty.

## Demand in the diagonal case

[`Admits.run`, `diagonalDemand`, `observe`](extension/TwoEventDemand.lean)
prove a restriction on W. If W(u,u) ≼ W(I,u), then for **every** term F,
even open,

    Sol(F(W(I,I))) ↔ Sol(F(W(Ω,I))).

Mark just the occurrences of u changed to I. Write x,y,z for the
original, changed and erased terms, erasing a mark by Ω. Require x ≼ y.
Supplying I for u makes x and y identical. Allow a stack of arguments
with their own triples and comparisons. Induct on the exact cost of a
successful head evaluation after supply. At variables a marked u would
require u ≼ I, impossible. At a binder, open it or pop an argument.
The triples and comparisons persist under substitution.

At an application, choose x →* t ⊑₀ v ←* y. Lift the first reduction
through the marks to get y →* y' and z →* z'. Transfer the surviving
marks in t to v, dropping marks below erased lower subtrees. Replacing
a variable cannot turn an unsolvable open term into a solvable one.
This gives new triples at t and v, each with the required comparison.
At v the erasure and y' have z' as a joint lower term. Hence if both
converge, so does z', also after supply with the corresponding stacks.
If either reduction crosses the root it strictly decreases the cost
after supply, so the induction applies at that endpoint. If neither
crosses, comparison splits into operator and argument comparisons.
Push the argument onto the stack. This proves the forward direction.
The converse follows by structural enlargement. Apply the same argument
inside an arbitrary observer to obtain the statement above.

For q = I the analogous assertion fails. Take W(u,v) = u(v I).
Both slices reduce to u I, W(I,I) converges, and W(Ω,I) diverges.
The [checks](checks/TwoEvent.lean) include this example and a literal
second event with q = u. Solvability tests alone do not establish
ℋ-equality. The [register](extension/Register.lean) illustrates how
a finite certificate can see information hidden from head observations.

## One designated middle in the transposed case

The [switch construction](extension/TwoEventSwitch.lean) takes
W(u,v) = u (v (F v)) for arbitrary closed F. Put

    A = λu.D (λv.u (v (F v)))          B = λv.I (v (F v)).

Then D A ↝ A I ↝ D B. There are reductions

    A →* λu.u (F I)             B →* λu.u (F u)         D A →* F I.

In particular A ≼ B iff F I ≼ F u iff F I ≼ F Ω. For the first
equivalence strip the binder and then the neutral head u. For the
second, substitute Ω in an open directed certificate, or use Ω ≼ u.

Assume F I is solvable and take **any** such certificate

    F I →* l ⊑₀ r ←* F u.

Since l is closed and r has at most the free variable u, one has
l ⊑₀ r[Ω/u] ⊑₀ r. Prefixing each with λu.u gives L, Z, R respectively.
All original hypotheses hold, and D Z reduces to r[Ω/u], a reduct of
F Ω. Thus D A =ℋ D Z iff F I =ℋ F Ω. In the excluded unsolvable
case both outputs of F are already unsolvable. By the
[fixed input criterion](extension/FixedInputs.lean), this one designated
middle for each open certificate suffices for the entire question.

## When both reductions can precede substitution

[Transfer](extension/TwoEventTransfer.lean) handles the additional
hypothesis F u →* p with l = p[I/u]. The upper reduction is still
F u →* r. Assume F I and F Ω differ in ℋ. There must be one-hole
contexts C and E, which can bind variables in their holes, with

    l = C[I]                   r[Ω/u] = E[I]
    p[Ω/u] ⊑₀ C[Ω] ⊑₀ E[Ω]     E[I] ≼ E[Ω].

Neither C[Ω] and C[I] nor E[Ω] and E[I] agree at any common
stage of complete development up to two-sided erasure. In particular,
when r[Ω/u] has no literal I, equality is forced for such certificates.

To see this, mark the residuals of u in p. Erasing all marks
after supplying I must prevent agreement at every common stage.
Otherwise p[Ω/u] and l would be ℋ-equal. One mark already suffices
with all others retained. At an application use monotonicity of
[demand](extension/CallDemand.lean) in the sibling. If the two
separate erasures each cost nothing, erase one and then the other.
Carry the enclosing context through this induction.

The chosen I survives in r[Ω/u] because l ⊑₀ r[Ω/u]. More generally
any normal subterm at an indispensable address survives literally in
every enlargement. The contexts agree off the hole up to structural
enlargement, so C[Ω] is a common pruning of E[Ω] and C[I]. If E[Ω]
and E[I] agreed at some common stage, the
[common pruning lemma](extension/Support.lean) would give the same
agreement for C[Ω] and C[I]. Finally E[I] =ℋ p[Ω/u] gives the
reverse comparison to E[Ω]. There is no inference from failure at
all common stages to ℋ-inequality.

Two issues remain here. A reduction of F I might use I in operator
position before reaching l, in which case it need not lift to F u.
Even with a lift, the new comparison on E[I] need not come with
another lift or with a smaller term.

## A minimum counterexample must duplicate a compound argument

[Minimum](extension/TwoEventMinimum.lean) starts with failure of either
orientation of the original two-event question. By the fixed-operator
and interval criteria this gives an interval

    a ⊑₀ m ⊑₀ t,     a =ℋ t,     a ≠ℋ m.

Minimize over **all** such intervals, including open ones. A node is live
if the subterm there and all its ancestors are solvable. For a natural c
count one for each live variable occurrence and c for each other live
node. Call this count w. Minimize w(t), breaking ties by total live size.
The choices c = 0 and c = 1 can give different witnesses.

* Every proper structural enlargement strictly increases w, since any
  newly live subtree has a live variable leaf. Replacing each term by
  its least pruning for simultaneous agreement preserves the interval
  and all three classes. Hence t is already its own least pruning up to
  two-sided erasure.
* Every reduct of t is again the top of a nonflat interval. Follow the
  reduction backwards through the two structural comparisons, keeping
  the reductions on the other terms in the forward direction. Neither
  w nor the tie-breaking size at equal w can fall below the minimum.
* Enlarge m within the interval to a maximal proper pruning of t.
  Every intermediate strictly below t and above m still differs from a
  in ℋ, since otherwise it would give a smaller top. Maximality forces
  the loss of exactly one argument. More precisely, t = C[f X] and the
  new middle is C[f Ω] up to two-sided erasure. C may bind variables in
  the hole. To see this, descend through a lambda. At an application
  restore just the operator, so one of the two components already
  matches its opposite. Descend into the other component if it remains
  solvable. Only an argument can have become unsolvable. At that point
  X is solvable and every solvable pruning of X must match it up to
  two-sided erasure. Replacing X alone by any ℋ-equal term preserves
  the bad interval, so X already minimizes w in its own class.

For **every live redex** (λx.B) Q in t, let mₓ count the live occurrences
in B of the bound variable. Then Q is solvable and

    (mₓ − 1) (w(Q) − 1) ≥ 1 + 2c.

A substitution cannot revive a dead open term. Thus the contractum
costs at most w(B) + mₓ max(w(Q) − 1, 0). The redex costs
w(B) + w(Q) + 2c. A strict decrease would decrease the cost at the
top since all ancestors are live. If Q were unsolvable the primary
cost could not increase, while total live size would strictly decrease.
This excludes that case and subtracting gives the bound.

For c = 0 each live redex uses its binder at least twice and its
argument has at least two live variable leaves. This excludes I,
projections and all single-leaf arguments, regardless of their number
of binders. For c = 1 the right hand side is three. These restrictions
apply to a minimized interval. They need not hold for the displayed
two-event calls or every subsequent reduct.

## Strict growth and bounds in the original test

[Spines](extension/TwoEventSpines.lean) strengthens the choice of
minimum. On live syntax, follow bodies and operators to form spines.
Start a separate spine at each live argument. List the head-evaluation
costs of the spine roots, first the root of the whole term, then the
arguments in left-to-right traversal order. There is exactly one entry
per live variable leaf.

The list decreases strictly in lexicographic order whenever a reduction
changes live syntax. A contraction reached along body and operator edges
saves two evaluator transitions, even after supplying outside arguments.
For a step in another spine the earlier costs cannot increase, and the
list strictly decreases at the latest on reaching that spine. A step
inside a dead subtree can leave the whole list unchanged. This argument
allows the length of the list to grow during reduction.

Minimize weight, then minimize this list. At a given weight its length
is bounded by the weight, so a minimum exists. This works for **any**
nonempty family closed under reduction, including any individual ℋ-class
and the family of tops of nonflat intervals. In the latter case raising
the middle still works. In this choice of minimum, every reduct changing
live syntax must have **strictly greater** weight. This improves the
bound at every live redex to

    (mₓ − 1) (w(Q) − 1) ≥ 2 + 2c.

In particular, counting leaves, mₓ and w(Q) are at least two each and
their sum is at least five. A term with at most four live leaves cannot
have a distinct mutually comparable partner. Indeed, minimize within
its ℋ-class. The bound excludes every live contraction in the minimum.
Every reduct then matches up to two-sided erasure. The structural
interval between any two such reducts is flat.

Consequently **every** nonflat interval a ⊑₀ m ⊑₀ t with a =ℋ t
requires at least 5, 6 and 7 live leaves respectively. The lower end
has a distinct mutually comparable partner. Each proper enlargement
adds at least one live leaf. Apply this to the exposed bodies X, U, Y
in the test after supplying I. Their lower and upper instances agree
in ℋ and a failure makes the middle different. Supplying I cannot
increase the number of live leaves. Thus the same bounds hold on
**X, U, Y themselves**. See the expanded [test](checks/TwoEvent.lean).

The list alone gives no global termination proof. Lexicographic order
on unbounded finite lists of natural numbers admits infinite descending
chains. The local bound also allows a rigid argument with a live redex.
For example, take Δ = λx.x x and Q = λy.y(y h) with h free. Then Δ Q
has five live leaves and contracts to Q Q with six. It is rigid.
Erasing either x makes the application unsolvable. Replacing the outer
y or inner y respectively in Q by Ω gives B with B B unsolvable,
immediately or via B (Ω h). Replacing h by Ω gives B B → B (B Ω)
→ (B Ω)((B Ω) Ω), also unsolvable. Every proper pruning loses a
leaf. This example is a hand check of the local condition only.

## Tracking each leaf through substitution

[Words](extension/TwoEventWords.lean) traces occurrences of **variables**,
including bound ones. Give each a distinct letter, its address read
backwards. Use a false edge for a body or operator and a true edge for
an argument. Initially each leaf carries just its own letter. When
substituting for an occurrence, prepend its word to the first leaf of
the argument, reached through bodies and operators. Other leaves of
that copy keep their words. This applies at every subsequent contraction.
For example in (λx.x x)(a b) the two copies of b have identical words.
The two copies of a have different first letters because the two
occurrences of x were different. This calculation is in the checks.

Every finite β-reduction has a trace, and every final word is nonempty.
For a letter k write Eₖ(T) for the erasure of each variable whose word
contains k. All letters can be tested against **the same reduction
plan**. Applying that plan to Eₖ(T) gives the erasure at the target
up to two-sided erasure. At a substitution, if the receiving variable
is marked, its replacement has a marked first leaf. Erasing this leaf
makes the entire replacement unsolvable. Otherwise substitution and
erasure commute up to matching unsolvables. Induction through binders,
parallel contraction and sequences proves the assertion.

For Z ⊑₀ U say that Z reads a letter of the traced U if the letter
occurs at a leaf whose address is live in Z. This is equivalent to
Z failing to lie below Eₖ(U) structurally. The equivalence follows by
descent through the constructors of the live part of Z.

Call X minimal here if X ≼ X' ⊑₀ X forces a two-sided match.
A strict structural pair with a minimal lower endpoint always exists
given a failure. Minimize the lower pruning retaining the reverse
comparison. If this reaches the class of the original upper endpoint,
take the original lower endpoint as the new upper one.

For any trace X →* U from such a minimal X and **any** Z ⊑₀ U
with X ≼ Z, the letters read by Z are exactly the live letters of X.
Indeed a missing live letter would give

    X ≼ Z ⊑₀ Eₖ(U) =ℋ Eₖ(X) ⊑₀ X.

By minimality erasing k would leave X unchanged up to two-sided
erasure, a contradiction. Conversely a letter initially outside the
live part stays outside it by the common plan property.

In particular take X ⊑₀ Y with Y ≼ X, X ≠ℋ Y. For **every** reverse
certificate Y →* V ⊑₀ U ←* X, copy the left reduction to X giving
X →* L ⊑₀ V. Both enlargements L ⊑₀ V ⊑₀ U gain live leaves.
Every letter on every new leaf of U is also on a different leaf of U
retained by L. Activated variables are counted as well as ones left
unsubstituted.

The [expanded implication](checks/TwoEvent.lean) also starts from
failure with a **smallest term X having a distinct mutually comparable
partner**, minimizing over all terms, then using the vector above.
This X is minimal since any proper pruning still comparing back would
have a partner too. Any sandwich X →* L ⊑₀ V ⊑₀ U ←* X with middle
different in ℋ has the same repetition property. For each live source
letter k let M be the structural intersection of V and Eₖ(U). Then

* either some leaf still live in Eₖ(L) has k in its word in U,
* or M =ℋ Eₖ(X).

Indeed if no such leaf exists then Eₖ(L) ⊑₀ Eₖ(U), whence
Eₖ(L) ⊑₀ M ⊑₀ Eₖ(U). The endpoints are ℋ-equal to the proper
pruning Eₖ(X), which is too small to have a distinct partner.

The obstruction is that erasures can kill the computation that made
a distinction visible. Also, copying an argument can preserve the
same letter in several subtrees. A proof needs to rule out these
repetitions in a strict sandwich or realize them in a strict example.
Neither the number of leaves nor the number of copies has a uniform
upper bound in the argument.

## Returning to a template

[Cycles](extension/TwoEventCycles.lean) allows three moves on open terms.

1. Reduce by β.
2. Enlarge structurally.
3. Generalize selected subterms to free variables. The same name may
   replace unrelated terms. A removed subterm may use the binders
   around it. Each inserted variable must be free in the whole term.

In a finite cycle **every edge of the first two kinds is a two-sided
structural match**. The third move makes no assertion about ≼.

Solvability propagates in the direction of all three moves. For the
third, run the successful head evaluation on the template. If a
replaced occurrence is reached, the new free variable succeeds with
any stack. Otherwise the same transitions apply. The template's
root events also run on any instance, including through substitutions
for local binders. Thus the length of the complete root run cannot
increase in any of the three moves, starting from a solvable term.

Consider one ordinary edge and a walk back. If the start is unsolvable,
so is the end. Otherwise all lengths on this cycle agree. A reduction
from an application therefore splits between operator and operand.
An enlargement preserves the constructor. Generalization may return
a variable, but a variable can never leave the variables by any of the
three moves. Hence a cycle from an application splits into cycles on
its children, and likewise at a lambda. Apply induction there. At a
variable an ordinary edge preserves the exact index.

For example suppose F x →* L ⊑₀ F T with x a variable. Even if x occurs
elsewhere in F we can generalize the last argument alone and return
to F x. Solvability of F x forces T to be literally x. In particular
a recursive expansion F x →* F (F (F x)) always starts unsolvable.
This rules out that whole approach to adapting the
[Selinger example](Sources.md#L78)
to ℋ.

On the diagonal W(I,u) generalizes to W(u,u). If the upper reduction
ends at Y and any walk leads from Y back to W(I,u), then

    W(u,u) →* X ⊑₀ U ⊑₀ Y

consists entirely of two-sided matches. This includes the case where
the right slice can be used unchanged. More generally, either choice
of q in a failed test precludes a walk from Y to X, both before and
after supply. For example no reduct of Y can lie structurally below
any independent refilling of the free occurrences in an ancestor of X
on the lower path. The original hypothesis gives the upper reduction
in the opposite direction. Reversing an arbitrary β step in a walk
would invalidate the result already at I x → x.

## Histories on one pair of runs

A failed original test forces the following obstruction in either time
direction. Start at the earlier of D A and D B. There are two ordinary
reductions, to D R and D L respectively. Give every constructor of the
source a singleton word with its own address. In the contraction

    app^p (λ^r x. b) a

prefix the inserted argument at each occurrence by the word 2 r 3,
retaining the variable's old word before this prefix. Prefix the root
of the result by p 0 r 1. These are ordered lists, with 0 through 3
reserved for brackets. Log the *operator's* word r for each firing.
Let P, Q contain the fired words for the two reductions respectively.
At D L and D R relate the words at matching live constructors from
left to right. Close under concatenation, the empty pair and matching
brackets of either kind. Equivalently use the intersection of all
such relations permitting this final structural match.

For every m there must be a smaller fork inside these four corners,
still failing flatness, with complete root runs on all four terms.
The two initial runs have one and the same list of operator words rs.
The runs ps on the lower result and qs on the upper result are obtained
from rs by deletions allowed by Q and P respectively. They have equal
length and every pair at corresponding positions satisfies the closed
relation. Draw the directed edges ps[i] → qs[i]. Some word in rs with
at least m occurrences of 2 lies on a walk from P to Q using only
these edges. Thus the word must grow through operand substitutions.
This last restriction matters. An arbitrary chain of substitutions
in a finite dictionary need not occur on *any* actual pair of runs.

Here is the proof in [History](extension/TwoEventHistory.lean),
[Projection](extension/TwoEventProjection.lean) and
[Route](extension/TwoEventRoute.lean). Substitution commutes with the
two word prefixes. A projected root firing therefore either disappears
at an allowed word, or survives with the same operator word and the
outer application intact along the reduction. Mark the words unable
to reach Q. All survive into ps. The marks are preserved along edges,
so by counting, they also all survive into qs with exactly the same
mask. Repeat in reverse for the words unreachable from P. Cut before
the first mark of either kind, or at the end. The two initial cuts
agree, as do the two final cuts. Both reductions now split into children
if the source is an application. If every word on the required
walks has fewer than m operand openings, all events crossed before
these cuts have the same bound. Failure passes to a child, since
structural intermediates follow matched turns.

The [termination proof](extension/TwoEventOperand.lean) strengthens
the argument of [RankPath](extension/RankPath.lean) based on
[Peng, Appendix A](Sources.md#L86). Take the number of operand openings
as rank. Any steps exposing a binder have rank at most the final
firing rank. Call a term safe if descent through constructors and
head steps below the bound terminates. Call a term ready if it stays
safe under renaming, added prefixes and any stack of safe arguments.
Substitution of ready terms into a safe term preserves safety by
induction on the latter. A head step either comes from the original
term or uses a ready head. To prove readiness after adding a prefix,
induct on the deficit from the bound, then the number of pending
arguments, then the safety proof. When a lambda consumes an argument,
the prefix 2 r 3 on that argument strictly lowers the deficit, so the
argument becomes ready and substitution gives a safe body. The prefix
on the result retains the old rank, and there is one fewer pending
argument. This second induction removes the need for a rank increase
on the result. All terms are now safe by structural induction.

This gives a finite sufficient certificate for equality. Assign each
symbol two nonnegative integer weights. Require positive sum only
for the symbol 2. On the
final live matches require the first word total to increase weakly
and the second to decrease weakly. These inequalities persist under
the history operations. At any point on such a walk the first total
is bounded by its final value on Q and the second by its starting
value on P. Their sum bounds operand openings. This test also forces agreement
at a common development stage on each structural side, even with two
different structurally ordered sources. No existence of these weights
for every fork is assumed or proved.

The [checks](checks/TwoEvent.lean) distinguish two short forks. At
E (E I), for E T = (λx.T) I with x fresh, contract the outer redex on
the lower path and the inner one on the upper path. The root and
inner body force both weights of 0 to vanish. Weight one just on 2
in the increasing direction works. At I (I I) the corresponding
fork forces both weights of 2 itself to vanish. Nevertheless both
labelled results agree after one more root event on each side.
Thus even the stronger certificate can fail before synchronization.

## Testing just one reduction in its actual contexts

For X ⊑₀ Y, X →* U, Y →* V, V ⊑₀ U, take **either** reduction.
At each contraction C[(λx.B) A] compare that whole term with
C[(λx.B) Ω], where C may bind variables in the redex. Suppose they
agree after some common number of complete developments. The number
may depend on the step. If such a path exists on the chosen side,
both X,Y and V,U agree at common stages. The other path is unrestricted.
This is [oneArm](extension/TwoEventWaiver.lean).

In particular, in the original test it suffices to check the
reduction of the earlier argument to its comparison endpoint.
One may even do every check under the surrounding D. The other
path begins with the two root events and needs no test. Thus every
path for the earlier argument in a strict instance must use at least
one operand which still matters in its whole current context.

First, in the [label comparison](extension/TwoEventScreen.lean) it
suffices to match the positions seen by a pruning of V agreeing with V
at a common stage. Give that pruning the words of V and develop it,
V and U to this stage. The two comparisons persist, with identical
words on the lower pair. Two-sided erasure there gives the required
full match between the new endpoints. Use a bound valid for arbitrary
finite lists of deletions, since the extensions add steps. Agreement
after extension gives agreement before it by adding the stages.

Next, maintain a pruning agreeing with the chosen term at a common
stage, whose live positions use no operand brackets. Start with the
whole term. Before a contraction intersect this pruning with the
one replacing A by Ω. The [common pruning lemma](extension/Support.lean)
preserves agreement. Perform the same step on the pruning wherever
the redex is present. At its live root, neither the application nor
the binder carries operand brackets, so the prefix on the result
still has none. All inserted arguments in the pruning are unsolvable,
hence their new brackets are invisible. The paired step preserves
agreement and proves the invariant, including under binders.

If this gives a pruning of U, intersect it with V. Otherwise the
pruning is already on V. Use operand counts decreasing from V to U
in the first case, increasing in the second. The zero counts on the
chosen side give the inequalities. This concludes the proof.

## Where growth must occur on both paths

The fixed operator and the final supply of I can both be removed
from the growth test. Each argument reduction in the exposed test
must itself contain a contraction capable of increasing the number
of live leaves. The condition on a contraction (λx.B) A is precise.

* Substitute anything for the outside variables, keeping x bound.
  Reduce the body and argument internally to B' and A'.
* Allow structural prunings b ⊑₀ B' and a ⊑₀ A'. Require that
  (λx.b) a be solvable and that b[x:=a] have strictly more live
  variable leaves than this redex.

This is a potential increase. A step need not itself increase size.
The counts before pruning already satisfy

    m ≥ 2,     w ≥ 2,     m + w ≥ 5,

where m counts the live occurrences of x in B' and w counts all
live leaves in A'. Indeed substitution adds at most m(w−1) leaves
when w is positive. Growing requires more than w new leaves, and
a dead argument cannot give growth. Both counts are monotone under
structural enlargement.

Here is the [one-arm theorem and its application](extension/TwoEventWeight.lean).
In a diagram X ⊑₀ Y, X →* U, Y →* V, V ⊑₀ U, suppose one path
never uses a potentially growing contraction. Then both pairs of
structurally compared terms agree at common stages. For X →* U one
may even omit the prunings in the test.

To prove this, keep a restriction on either path that is stable
under outside substitution and internal reduction. On the path out
of Y also require stability under pruning to a solvable redex.
The rules above have these properties. For example a reduction
after pruning can be copied upwards, leaving the pruned result
below a reduct of the original. Two successive outside substitutions
compose. Hence the permitted redexes still do not increase the
number of live leaves when actually contracted. The same holds in
context and for parallel steps, by reducing the children first.

Apply the [commutation and copying argument](extension/Slide.lean).
A failure gives a span S ⊑₀ T, S →* Z ←* T where S and T fail
agreement at every common stage. The two paths retain the respective
restrictions. Copy the upper reduction down and commute the result
with the other reduction. This gives another failed span with Z
as its upper term. Minimize the leaf count of T, breaking ties by
the spine cost vector. Then S has fewer leaves than T. Also Z must
have strictly more leaves than T. Otherwise the spine cost lemma
forces a two-sided match of T with Z. In that case S ⊑₀ T, S →* Z
and the **empty** path T →* T already give agreement by the preceding
one-arm theorem. Thus both paths of the selected span increase
size overall. Either restriction gives a contradiction.

For the two-event application first test the earlier argument's
original path. If the earlier argument is already λu.M with
M[u:=I] = D B (writing B for the later argument), the passage
from D (λu.M) to D B uses two permitted steps. D uses its parameter
only once, and I as an argument has one leaf. Hence the later
argument's path also requires potential growth. In general expose
the earlier argument and refine both comparison endpoints and the
middle together by confluence and copying. The conclusion about both
paths refers to this refined diagram. It also holds on both open
slices in the forward case, as supplying I gives a common source
and preserves permission.

As a check, arbitrary mixtures of D as operator, I as operator
or argument, and steps deleting a syntactically unused argument
are permitted on a single side. In both growing families the
iterator at every length reduces to I by permitted steps. Its
application therefore reduces to any supplied payload by permitted
steps as well. The checks use an arbitrary enclosing context and
leave the competing reduction unrestricted.

## Recurrence with the original contraction lists

Start with a strict fork

    S →* X ⊑₀ M ⊑₀ Y ←* S,     X ≠ℋ M.

Choose any list of single contractions for each arrow. The two lists
give independent tests. The first list is used at Y, the second at X.
To use a contraction (λx.B) A from a list, substitute once for outside
variables and reduce the body and argument separately. For the first
list allow structural pruning of the resulting components. For the
second allow structural enlargement. A solvable instance requires the
original redex to have been solvable. These permissions persist under
substitution and internal reductions. Indeed one can follow internal
steps on the changed pair back through the structural comparison.
Write h for the resulting restriction, fixing one list throughout.

Call a term a starting point if it is the top (first list) or bottom
(second list) of a nonflat structural interval whose endpoints reduce
to a common term, with the path from that point using h. A term
qualifies if it reaches a starting point by h alone. Every qualifying
term has a distinct mutually comparable partner. Give it one unit plus
the weights of its children. Give a nonqualifying term weight zero.
Thus one counts only the connected qualifying part at the root.

[The recurrence](extension/TwoEventSites.lean) is as follows. From any
qualifying term there is a path, using h and descent to children, to
a redex allowed by h. All terms along this path qualify. Firing this
redex strictly increases weight. The contractum and **at least one
immediate child of it** qualify. Repeat starting at that child, with
the same list, the same direction and no extra permission. In
particular no chosen term or intermediate can be ℋ-equal to any
of the original growing calls, the repacked calls or their repacked
stream. The preceding leaf bound and this new weight test need not
select the same site.

Here is the proof. Commute the two paths of the fork. The common
reduct supplies the initial interval with the required restricted
path. From any starting point, the common reduct is a new starting
point. Copy the restricted path through the middle to the other
endpoint in the allowed direction. Commute that copy with the other
path. The new middle remains different in ℋ, since it is an ordinary
reduct of the old one.

Among starting points reachable from the given term by the permitted
moves, minimize the weight, breaking ties by length of the complete
run of root events. If the restricted path does not increase weight,
the common reduct has the same weight and the same run length. The
other endpoint also has that length, by structural comparison and
solvability. Thus at an application both paths split without firing
the root. At an abstraction both pass under the binder. At least one
child now has its own nonflat interval with the same restriction,
contradicting minimality. A variable cannot give a nonflat interval.

So the restricted path increases weight. Locate a step where it
increases, developing the children of a parallel contraction before
the root. Qualification propagates backwards along permitted steps.
Consequently an increase in a child can be followed down while
keeping every enclosing term qualified. At the chosen root firing
the initial weight is positive, so the final weight is at least two,
as required.

[Application to both time directions](extension/TwoEventReplay.lean)
uses the open slices. Supply I to get the common source and the
structural interval, retaining just the permissions supplied by each
**open** list. This adds no automatic permission to fire either fixed
call. In the backward case the left slice is W(I,u), the right one
W(u,q). Structural order still determines which list permits pruning.

The next question is whether the two recurrences can be made
compatible with one another and the original structural middle.
At present each recurrence can select a new interval independently.
There is no proof that the qualifying region comes from a split
argument alone. Substitution may activate a computation even when
the function and argument separately have no distinct partners.

## A succession of overlapping histories

A strict interval in the original test gives arbitrarily many
successive rows of the following construction. The structural middle
in every row is a reduct of the **original** D Z. It stays distinct
from the lower term in ℋ. There are no choices of weights in the
construction.

Start with labelled reductions T → X and T → Y, with
X ⊑ M ⊑ Y after forgetting labels. In the test take T to be the
earlier term with distinct constructor names, X and Y the results
D L and D R, and M = D Z. Use the
[labelled diamond](extension/TwoEventGrid.lean) to reduce X and Y to
one and the same labelled W. At the live positions of X make a new
label recording the two old words at X and Y. Use disjoint copies
of the alphabet, leaving 0 through 3 available for new firings.
Write π and ρ for reading the left and right copies, respectively.
Either reading retains all new brackets.

Take the shape of X as the new common source. Copy X → W into it
to get A and copy Y → W down through the structural match to get B.
Each parallel step can be copied on solvable subterms, doing nothing
inside an unsolvable one. This gives B ⊑ M′ ⊑ A with M → M′,
X → B and A structurally equal to W up to unsolvables.
At each live pair p in B and q in A the readings ρp and πq agree
as **words**, since both read W. Additionally πp and ρp, and likewise
πq and ρq, are related by the old relation whenever that relation
on the matching words of X and Y is closed under the history
operations. These three conditions together are again closed.
Repeat with B and A as the endpoints.

The following obstruction holds in **each** new row. Take any
pruning U of B retaining its live labels and agreeing with B after
common development. Price the preceding alphabet by any nonnegative
integer weights with positive price for 2. Some position live in U,
with words p and q in U and A, has

    cost(πp) + cost(ρq) < 2 cost(ρp),     ρp = πq.

For the [proof](extension/TwoEventConvex.lean), charge a word the
two prices of its readings. If every position passed the opposite
weak inequality, this inequality and the overlap of costs would
propagate to all pairs on the walks in the history argument.
The successive first differences on each walk would be nondecreasing.
Thus each first price would be bounded by the larger first price
at the two ends. The ends belong to finite lists of fired words.
Since the first price counts at least every new operand opening,
the bound forces synchronization, even with the pruning. This
contradicts strictness. The [iteration](extension/TwoEventWindows.lean)
and its [specialization to both time directions](checks/TwoEvent.lean)
keep the quantifiers explicit. At this stage the witnessing position
may depend on the prices.

## Simultaneous witnesses in all columns

For each final row and each allowed pruning there is a **single
finite list** of live matching positions, allowing repetitions,
that works for every price. In row n+1 project each position back
through the n+1 pairs of readings. There are n+3 successive
words, with each neighbouring pair in the original closed relation.
Write H(i) for the sum of the costs of the words in column i of
the list. For any nonnegative integer prices on the original
alphabet, positive on 2, we have simultaneously

    H(i) + H(i+2) < 2 H(i+1)    for every 0 ≤ i ≤ n.

Here is the arithmetic behind the [common list](extension/TwoEventBalance.lean).
Use the finite set of live pairs in the pruning with the stated
overlap. Each contributes a linear form on prices, twice the middle
cost minus the other two costs. For every admissible price some form
is positive. We want a sum of copies of these forms nonnegative on
all unit vectors and positive at the unit vector of 2.

[Eliminate](extension/TwoEventEliminate.lean) one unit vector d at
a time. Keep forms nonnegative at d. For f(d) positive and g(d)
negative include also the combination −g(d)f + f(d)g. The property
of having some positive form at every admissible price k is preserved.
If the positive form at k is discarded, choose among discarded forms
positive at k one maximizing g(k)/(−g(d)). The price
−g(d)k + g(k)d is admissible. A form positive there must have
nonnegative value at d, by maximality of the ratio. Combining it
with g therefore gives a form positive at k, also if its value at d
is zero. Earlier nonnegativities persist. There are only finitely
many letters in the initial list. After eliminating all of them,
take a form positive at the unit vector of 2. Decomposing prices
into unit vectors proves the assertion.

For the [column conclusion](extension/TwoEventColumns.lean), the
three words in each successive triple are obtained by a common
choice of readings on the three immediate projections. This follows
by induction from the overlap equations. Pull any price back along
this choice. It still assigns a positive price to 2, so the very
same list witnesses the strict midpoint inequality. In particular,
counts for every other symbol are weakly concave too, by taking its
price arbitrarily large. The list can depend on the row and pruning.
No bound on its multiplicities or the column lengths has been proved.

## Which histories must become indistinguishable

There is a separate obstruction on the **original** two lists of
possible deletions. Call an equivalence on words predictive for R
if any two R-steps starting in the same class end in the same class.
There need not be a step from every word. Let E be the least such
equivalence in the forward direction, and F the least in the reverse
direction. Form these by closing reflexivity under symmetry,
transitivity and the indicated rule for a pair of steps.

If the interval is strict, there is a single operator history u
on an actual excursion as above such that histories v on actual
excursions with **arbitrarily many operand openings** satisfy both
E(u,v) and F(u,v). Here R may be taken to be the original forced
relation. The excursions can differ. Neither equivalence requires
compatibility with any operations on words.

For the [proof](extension/TwoEventClasses.lean), fix one possible
start and one possible end. Choose a walk between them if any exists.
The classes along this walk predict the classes on all other walks
up to its length. If a walk continues beyond the last class and
returns to it, choose one such nonempty return. Its finite list
of classes predicts all continuations ending there, by cycling.
Otherwise there is no continuation to consider. Hence finitely
many classes cover all walks between the two finite lists. Repeat
in reverse. Within some fixed intersection the operand counts on
actual excursions must be unbounded. Use one of the words of this
intersection as u. This argument concerns only the words actually
needed in the projection proof.

One [finite sufficient test](extension/TwoEventPhase.lean) assigns a
vector of signed integer prices to each letter. Choose a function on
the coordinates. On live matched words require the later total at
each coordinate to equal the earlier total at its image. Require the
same for both pairs of added brackets. Vector equality then predicts
the next vector. If even one coordinate is nonnegative on all letters
and positive at 2, equality follows from the obstruction above.

On I (I I) two coordinates suffice. Interchange them. The first
charges one for 2 and zero elsewhere. The second charges one for
2, 4 and 10, minus two for 6 and zero elsewhere, using the names
in the [checked example](checks/TwoEvent.lean). This handles the
very match that defeated nonnegative monotone prices. It remains
open whether actual strict intervals can meet the two-sided
indistinguishability condition.

## Following an erased variable through both reductions

In the designated transposed test, the earlier lifting hypothesis
can be removed if we track a **variable occurrence** in place of an
intact identity. This includes the case in which the supplied identity
fires. Fix any two lists of contractions witnessing

    F I →* l ⊑₀ r ←* F u

with F closed and u the free variable. Suppose F I and F Ω differ
in ℋ. Write n and m for the respective list lengths. Then there
is a single infinite sequence of triples

    Xᵢ ⊑₀ Zᵢ ⊑₀ Yᵢ,     Xᵢ =ℋ Yᵢ =ℋ F Ω,     Zᵢ =ℋ F I.

Z₀ is l and Y₀ is r with λx.Ω supplied for u. There are exactly
n parallel layers from each member to the corresponding member
of the next row. Their live contractions come from the first list
by outside substitution, internal reduction and structural pruning.
In addition Xᵢ goes to Yᵢ₊₁ in m layers using instances of the
**open** second list by outside substitution and internal reduction
alone. Empty parallel layers are allowed.

At one address in Zᵢ and Yᵢ we have the very same variable index.
Replace it by Ω in both to get Bᵢ and Oᵢ. We have Xᵢ ⊑₀ Bᵢ ⊑₀ Oᵢ.
Neither erasure agrees with its source at any common development
stage. The first selected leaf in l carries the letter of the variable
of the original input I. At each transition the newly selected leaf
in Zᵢ₊₁ carries the letter of the previously selected leaf in Zᵢ,
when that leaf alone was marked. This uses the rule for prepending
words at substitution. It is not asserted that Bᵢ or Oᵢ is in a
different ℋ-class from its source.

To prove this, [copy parallel layers](extension/TwoEventTrack.lean)
while retaining the erasure equations up to two-sided matches.
Start with X ⊑₀ Z ⊑₀ Y, X and Z distinct in ℋ, and reductions
Y → L ⊑₀ R ← X with the two permissions and layer counts.
Let X be below the erasure of a marked leaf of Z and suppose this
erasure prevents agreement at common stages. Copy the path out of
Y down to Z → E, then through the erasure and down to X → D.
Erasing the marked letter in E still prevents agreement. If every
single leaf carrying it could be erased harmlessly, then erasing
them together would be harmless by demand monotonicity in the
sibling. [Pick one](extension/TwoEventLeaf.lean). Along E ⊑₀ L ⊑₀ R
its variable survives at the same address with the same index and
remains indispensable by the common pruning lemma.

The [next row](extension/TwoEventRelay.lean) is D ⊑₀ E ⊑₀ R.
The paths from X to D and R commute to a common target with
the same layer counts on opposite sides. This supplies the next
pair of reductions with literal equality at their ends. For the
[first step](extension/TwoEventStream.lean) use X = F (λx.Ω),
Z = Y = F I, the given reduction to l and the supplied open
reduction. Mark the variable of the identity. The erased term is
exactly X. Closedness of l gives the required comparison after supply.
Classical choice iterates the construction. The
[check](checks/TwoEvent.lean) expands the infinite sequence and
the address conditions.

## The mark must pass through nested arguments

Count only right edges of applications on the way to a leaf.
A leaf is live when every subterm along its path is solvable.
[Stabilization](extension/TwoEventDepth.lean) holds under just

    Xᵢ ⊑₀ Yᵢ,       Xᵢ →* Xᵢ₊₁,       Xᵢ →* Yᵢ₊₁.

Given any k, eventually every live leaf in Yᵢ at depth less than
k is live in Xᵢ at the same position. If X₀ is unsolvable, Yᵢ is
unsolvable from i = 1 on. Otherwise the number of events to
expose the first lambda or reach a neutral head cannot increase
along the X sequence. Pass to the tail where it is constant.
It agrees across each structural comparison. By projection,
none of the indicated reductions can now fire the root. Thus
the hypotheses descend to the body of a lambda, or separately
to the operator and argument of an application.

Descent to an argument costs one unit of k. To justify descent
through operators and binders, use a second bound, the length of
a finite head evaluation for **some** substitution and stack.
This bound persists under reduction. Passing to the operator
consumes a push and passing under a lambda consumes either a pop
or a step under the binder. The existential substitution is what
allows this last case even if the stack is nonempty. These two
inductions give a single tail for all the positions in question.

In the sequence above, the selected position is live in Yᵢ
and absent from Xᵢ, so [its depth tends to infinity](extension/TwoEventEscape.lean).
[Infinitely often](extension/TwoEventInsertion.lean) in the actual
n layers out of Zᵢ there is a solvable contraction (λx.b) a,
measured after its two subdevelopments, with the selected letter
live in a and x live at depth at least two in b. Indeed an old
body letter keeps its depth, even when prepended to a new word.
An inserted argument letter at depth j moves from depth 1+j
to depth d+j, where d is the depth of the binder occurrence.
Following the increased depth back to the unique original mark
proves the assertion. The event records an actual layer and
subcontraction. It need not identify the particular copy of the
letter that survives all the way to the new selected position.

There is also a [one-sided test](extension/TwoEventWidth.lean)
independent of the chosen letter. Suppose each allowed solvable
contraction on one arm has either all live binder occurrences at
depth at most one or all live argument leaves at depth zero.
These conditions bound the maximum live depth after substitution
by the old maximum. The bound propagates through contexts and
parallel layers. In a failed span, copy the upper arm downwards
and cross it with the lower arm. The next upper term is the old
common target. Iterating gives exactly the diagram above, still
with a live difference in every row. A bound on either arm keeps
all upper terms within the initial depth bound. This contradicts
stabilization.

For [the two-event test](extension/TwoEventShallow.lean), require
the local condition after every outside substitution and internal
reduction. It then survives pruning, since a live occurrence
survives in the larger term. Both steps D (λx.b) → (λx.b) I →
b[I/x] satisfy the condition. Thus in either orientation the
same refined argument paths that need growth in the leaf count
also need a site on **each** path allowing a live occurrence at
depth at least two together with a live argument leaf at positive
depth. The two requirements can refer to different sites.
Every contraction with body x x … x, associated to the left with
any number of copies, passes this depth test. The padded identity
rows pass it in arbitrary contexts for every index.

## A finite test with signed counts

Label constructors by distinct names, retaining 0 through 3 for
brackets as in the history construction. Start with a return

    X ⊑₀ Y,      X →* A,      Y →* B,      B ⊑₀ A.

Names agree on the live part of X. At **each** position live in B
add up the prices of the letters of its history, and likewise
at the same position in A. Write P f and Q f for the resulting
columns for B and A respectively. Prices are arbitrary integers
on a fixed list of d names, zero everywhere else including on
brackets. A repeated letter contributes repeatedly.

For the open certificate F I →* l ⊑₀ r ←* F u take

    X = F (λx.Ω),   Y = F I,   A = r[λx.Ω/u],   B = l.

Give the variable leaf of the input I a private name, 4. Let e
charge one for 4 and zero elsewhere. The following is sufficient
for F I =ℋ F Ω. Find d+1 columns of prices f₀,…,f_d with

    f₀ = e,       Q f₀ = 0,       P fᵢ = Q fᵢ₊₁  for 0 ≤ i < d.

All equations are on the **two given reductions**. It also suffices
to terminate a chain with zero at any earlier point. There is no
bound on how far the eventual equalizing reductions may go. A
solution over the rationals works by clearing denominators, since
nonzero scalar multiples detect the same vanishing.

Call f null at a labelled term if some reduct has zero total at
every live constructor. This property persists along reductions.
Indeed zero on live constructors persists since substitution and
firing add prices and never introduce live syntax out of a dead
subterm. The labelled square joins the vanishing reduct with
any other reduct. Nullity passes down any structural comparison
matching prices at the live positions of the smaller term, by
copying the witnessing reduction. In particular, if P f = Q g
and g is null at Y then f is null at Y. Go down from Y to X,
forward to A, down to B with the changed prices, and back up the
reduction to Y. This is the [transfer lemma](extension/TwoEventSigned.lean).

To prove the [dimension bound](extension/TwoEventFlag.lean) put
K₀ = {0}, Kᵢ₊₁ = {f | Q f = P g for some g in Kᵢ}.
These are increasing subgroups closed under integer multiples.
We have fᵢ in Kᵢ₊₁. If any nonzero multiple of fᵢ is already
in Kᵢ, subtract the witnessing chain of length i from the scaled
initial segment. The last difference is zero. Apply transfer
backwards i times. Thus a nonzero multiple of f₀ is null, so f₀
is null. Otherwise the d+1 columns are independent. Indeed one can
eliminate a coordinate nonzero on f₀ from all later columns
by multiplying each by the pivot and subtracting a multiple
of f₀. Each later column still avoids its earlier subgroup
even after any nonzero scaling. Drop the first column and that
coordinate and repeat. This cannot continue beyond d coordinates.

To recover [erasure](extension/TwoEventErase.lean), replace a whole
subterm by Ω whenever its root history contains 4. One labelled
parallel step and the corresponding choices on the erasure
produce erasures again, up to matching dead subterms. In a β step
an erased operator makes the application dead, and the name in
its history marks the result root. Otherwise erasure commutes with
the substitution. Thus nullity of e implies agreement after common
development with the initial erasure. In the [input case](extension/TwoEventShift.lean)
this erasure is F (λx.Ω). The same reasoning applies to a whole
structural interval when the named erasure is below its middle.

The [two checked forks](checks/TwoEvent.lean) illustrate the
constraint on copying. In the first take

    F u = (λa.(λb.I) u) I.

After supplying the input, fire the outer redex for B and the
inner one for A. Price the input leaf, then the leaf of the final
I, then nothing. This works. In the second take

    F u = (λg.(λa.(λb.g) u) g) I.

Contract the redex supplying g on both sides before making the
same two choices. Both results still have raw term (λb.I) I.
But the two I bodies on the Q side now have exactly the same
history, where the P side requires prices zero and one. No first
shift exists. This example refutes universal solvability on a
prescribed pair of reductions. Both inputs give equal outputs.
The issue is whether some further choice of reductions can always
remove the conflicts introduced by sharing.

## Reversing an open template after substitution

Use an environment s to read a template b as b[s]. A [move](extension/TwoEventAbsorb.lean)
from (s,b) to (t,a) gives b[s] =ℋ a[t] and sends each pruning of b to
a pruning of a by another such move. The constructors include ordinary
transport, a change of variables with equal interpreted values, and
replacement of an atom by anything with the same value. Here an atom
is a template whose every pruning either becomes unsolvable or agrees
with it in ℋ after substitution. One can also bind an entry back into
a redex. Moves compose and work under applications and abstractions.

If a ⊑₀ m ⊑₀ b and there is a move from (s,b) to (s,a), then b[s] =ℋ m[s].
Indeed m moves to a pruning of a. Repeat with top m. Live size drops
unless m already matches b on both sides. In particular, suppose
sᵢ =ℋ dᵢ[s] for every component of a simultaneous substitution d.
Then b[d] →* a suffices. The fixed points need no uniform unfolding.
For instance, if b[C(x)] →* b[x], d ⊑₀ t ⊑₀ C and U =ℋ d[U],
then b[U] =ℋ b[t[U]]. Run the absorption plan also on b[d] and b[t]
to obtain the lower end and middle.

A [reverse β step](extension/TwoEventValue.lean) works if the argument
is an atom in the local environment, regardless of multiplicity.
Replace each copy by the variable carrying the argument's value, then
bind. In both orientations the two open W slices move to each other
when read at I. Thus a reverse move along the upper arm suffices.

## A common threshold on the upper arm

For two distinct ℋ-classes α, β take a [chain](extension/TwoEventColours.lean)
of nested prunings whose values after interpretation are alternately
in α, β, α, …, α. Count pairs of changes. The count is bounded by half
the live size. Every move preserves attainability of each count by
repeated lifting of the next pruning, starting at the top.

In the original test take α = [D A], β = [D Z] and read the slices at I.
Use the maximum n ending at X. It bounds the count ending at the source
of the upper arm since this source moves to X. At Y one can append U
and Y to reach n+1. On **every** serialization of the upper arm there is
a [first gain](extension/TwoEventOnset.lean) of that count. The redex
must duplicate its operand. The operand, its contractum and the entire
result in context must each have a pruning with solvable value in a
different ℋ-class after the relevant substitution.

For closed F with F I →* l ⊑₀ r ←* F u use α = [F Ω], β = [F I].
Now allow chains to end at any pruning. Maximize at l to get n.
Starting with F Ω ⊑₀ F u and moving to l at I ensures existence.
At I the count on F u is at most n. At Ω the count on r is at least n+1
since l is closed and one can append l and r. Every count attained
under Ω is attained under I as well. Simply put Ω in place of u in
the whole chain. Consequently on any upper list the [first crossing](extension/TwoEventOrder.lean)
of n+1 at I occurs **at or before** that at Ω. Equality follows
if there is any cut with a reverse move for the prefix at I and a
reverse move for the suffix at Ω. This does not require one reading
that works throughout. Existence of such a cut in general is open.

## Two single-leaf changes in the original classes

One can now force changes of **actual ℋ-class** in the preceding
infinite diagram. The changes are on inner prunings. Let P be
membership in [F Ω], or any union of ℋ-classes containing [F Ω]
and omitting [F I]. Keep Xᵢ, Zᵢ, Yᵢ in their original classes and
keep the original layer counts and permissions on all four paths.
In every row one can simultaneously choose

    Xᵢ ⊑₀ aᵢ ⊏₀ bᵢ ⊑₀ Zᵢ ⊑₀ cᵢ ⊏₀ dᵢ ⊑₀ Yᵢ.

* Deleting a single variable in bᵢ gives aᵢ. P holds on aᵢ and
  fails on bᵢ. Deleting a different variable in dᵢ gives cᵢ.
  P fails on cᵢ and holds on dᵢ.
* Every proper intermediate pruning in either small interval has
  the answer at the lower end. Here proper means it differs from
  the upper end up to two-sided erasure. In particular deleting
  **any** upper live variable absent from the lower term changes
  the answer. Both selected variables are indispensable for
  simultaneous agreement in the full Yᵢ. Each of their depths
  tends to infinity.
* The selected position in b₀ descends from the variable of I.
  Within each small interval the next two terms lie between
  reducts of the present two, with the same n layers. The new
  selected leaf carries the previous one's letter. For each sign
  separately there are infinitely many nested insertions in
  these layers.

For the [single-leaf step](extension/TwoEventPivot.lean), develop
the two ends with the same choices. The lower result matches
erasing the marked letter throughout the upper one. Restore
the affected variables one at a time. At some restoration the
answer changes in the required direction. Keep the address and
minimize the upper term in this last interval subject to retaining
its answer. The same cut on it still gives the previous lower end
up to two-sided erasure, by structural intersection. This proves
the condition on proper intermediates. The [other live variables](extension/TwoEventChoice.lean)
follow because their deletion still lies above the lower end.

To [iterate](extension/TwoEventBands.lean), first pull the upper
path down through the second small interval and then the first.
The two uses agree on the middle reduction by construction.
Cross the resulting bottom reduction with the diagonal and repeat.
For the initial second interval use the same restoration argument
on l ⊑₀ r[λx.Ω/u] with the opposite answer. Only the full endpoints
are asserted to remain in the three prescribed classes for general P.

## The order of actual occurrences

Keep the two occurrence maps from the [projections](extension/TwoEventIndices.lean).
For each common final index j write f(j), g(j) for its initial
positions on the lower and upper paths. Both maps strictly increase.
One can cut immediately before any common survivor with f(j) = g(j),
or at the end if the run stays below the bound. Thus by the same safe
descent as for the earlier walk, at some [smaller fork](extension/TwoEventDetour.lean)
the first position i with at least m operand openings exists and
neither i nor any earlier position is such a common survivor.
Take m larger than the operand counts in P and Q.

Draw the edges f(j) → g(j) between positions. At i both edges exist,
since i is too expensive to omit. In either direction the component
moves strictly in time until it reaches an actual omission. This
[walk](extension/TwoEventWalk.lean) goes from a position omitted on
the upper path to one omitted on the lower path and never switches
between positions merely because they carry the same word.

With nonempty initial words, the finite matched results give a
[bound K ≥ 2](extension/TwoEventRatio.lean) on the ratio of lengths
in either direction. Concatenation and matching brackets preserve
it. Fix any d larger than all lengths in P and Q and put m = d K^k.
The position i has length at least m. On each side of it the first
crossing of each threshold d K^j, for j < k, has length in
[d K^j, d K^(j+1)). These [crossings](extension/TwoEventClimb.lean)
occur in order towards i. This proves [Index.original](extension/TwoEventPeak.lean)
in both directions. It also proves [Index.necessary](extension/TwoEventMonotone.lean)
for every representative with a distinct mutually comparable partner,
with any choice of nonempty initial words. Descending by root turns
and children must reach a solvable term with arbitrarily many strict
increases followed by arbitrarily many strict decreases as a subsequence
of one complete run. The term reached may depend on k.

## A syntactic class with no decrease

Require every lambda body either to be another lambda or to have
the form x M₁ … Mₙ, where x is its own parameter and n ≥ 1.
This [condition](extension/TwoEventDirect.lean) is stable under
substitution of terms in the class, so it survives every visit.
An operator's firing word is at least as long as the sum of the words
on its left spine before exposure. Each step used for exposure stores
at least that much at the new root. When another turn follows the
firing, the body was an application and substitution has put the
firing word on its operator spine. Hence consecutive lengths cannot
fall. This excludes any distinct mutually comparable partner. In
particular the fixed input implication holds for all F in the class
by applying the result to F Ω. Returning x alone would also copy the
word, but it can end up at an application root outside the next
operator spine.

## Which lambda was copied

A [finite graph](extension/TwoEventLinks.lean) can be read from one
labelled fork. Number only the lambdas consecutively from 5. Give all
other constructors number 4. Take the last letter of the word on
each lambda. It is the number of its original binder because all
extra material goes on the left. At every live pair of lambdas in
the final comparison put an edge from the lower number to the upper
number. Add isolated loops at 0, 1, 3 and 4 for the empty word, closing
brackets and nonbinders. These conventions make the test on last
letters closed under concatenation and both kinds of brackets.

In a failure pick an arbitrarily expensive operator word h as in
the excursion argument. There must be a choice on a cycle in each
of the following directions from **one and the same** h.

* Follow edges forward towards a number allowed for deletion on the lower path.
* Follow edges backwards towards a number allowed for deletion on the upper path.

The allowed lists may overestimate the firings. Use the exact lists
extracted from the chosen reductions to interpret the stops as actual
firings. The two cycles can lie in different strongly connected
components.

A [choice](extension/TwoEventExits.lean) at i means there is an edge
to j from which one can return to i, and either i is a prescribed
stopping number or there is an edge to a different k from which
one can reach a prescribed stop. The edge to k need not leave the
strongly connected component. These conditions apply even when the
graph uses only the pairs on the two actual tapes, mapped to any
finite set of observations of the histories that covers all possible
matched pairs. See [Origin.conflict](extension/TwoEventConflict.lean).

Indeed if all vertices on a path to a stop are distinct, its length
is bounded by the number of vertices. The ratio bound then bounds
the initial word in terms of the finite lists of possible omissions.
So take h beyond that bound. Read each path backwards from the stop
until a vertex repeats. The suffix to the stop before the repetition
has no duplicate. The two visits to that vertex must therefore choose
different next vertices, or the later visit is the stop itself.

It suffices on **one** arm that the surviving lambda numbers be
distinct and that none be fired on that arm. This is
[Origin.one](extension/TwoEventIndependent.lean). In that direction
the graph gives a partial function and the stops have no outgoing
edge. For an easy test on unlabelled terms, at each contraction
(λx.B) A require either that x occur at most once in B or that A
contain no lambda. Count occurrences even under binders. At every
name the [tally](extension/TwoEventTally.lean) of copies still
present plus those fired so far cannot increase. In substitution
the contribution from the operand is multiplied by the number of
occurrences, which only matters when that contribution is positive.
This proves the condition for the whole list.

Consequently in a strict instance, on **every** list reducing the
earlier argument to its comparison endpoint, some step duplicates
a term containing a lambda, in its actual syntax before any outside
substitution. See [Origin.earlier](extension/TwoEventSupply.lean).
The other arm is unrestricted. The checks include the contraction
under a binder duplicating the full binary application tree of
height n at every leaf of a tree of height n+1 for arbitrary n.
The operator and argument can both grow without bound in this test.

The two choices alone are insufficient. For example take
(λx.x x) I → I I → I on both sides. The numbered lambda of I
is both fired and retained, giving a loop with a stop in both
directions, while the results are identical. This example only
tests the graph of the original comparison.

## The open arm must copy a lambda too

The [open substitution theorem](extension/TwoEventOpen.lean)
applies to an arbitrary template d, a possibly open unsolvable
term a and any term b. Suppose

    d[b] →* l ⊑₀ r[a],     d →* r.

If the second reduction has a list on which no step duplicates
an operand containing a lambda, then d[a] =ℋ d[b]. This is a
condition on d →* r before substitution. There is no corresponding
restriction on the first path.

Number the lambdas in d and follow the second list. For the comparison
start instead with d[a] ⊑₀ d[b]. Copy the second path at a and
label the other path from d[b] to l. The two sources match on all
live positions by using the same prefixes in the two substitutions.
Copies of a may introduce an arbitrary number of repeated names.
However a remains unsolvable under lifting. In a live pair of lambdas
at l ⊑₀ r[a] the upper lambda must therefore come from r. In fact
their list of names on the upper side is a sublist of the original
list for r. One proves this by induction, allowing an extra prefix
at the root. At an inserted unsolvable, the corresponding lower
term is dead. At a retained lambda, a prefix preserves the last
letter. Consequently the upper names in this graph are still unique
and disjoint from the terminations on that arm. This precludes
the backwards choice on a cycle and proves equality of the sources.

Now let F, B be closed and F B →* l ⊑₀ r ←* F u. Closedness of l
gives l ⊑₀ r[Ω]. Apply the open theorem with d = F u, a = Ω and
b = B. Alternatively if the list from F B passes the same test,
use the ordinary fork at F B with middle r[Ω] and upper result r[B].
Either way F B =ℋ F Ω. For B = I the contrapositive
[Origin.twoLists](extension/TwoEventOpen.lean) applies to **both
original lists**. Each must duplicate an operand that already
contains a lambda. The duplicating contraction need not itself
be the one where the colour count increases.

## Test at every join

Consider F I →* l ⊑₀ r ←* F u as above. If F I and F Ω differ in
ℋ, choose the common threshold n+1 on the open list as above.
For **every** join

    l →* j ←* r[I/u]

both lists must duplicate terms containing lambdas. Every list
from l to j must also gain that very same threshold somewhere,
now measuring prunings with no substitution. Joins exist by
confluence at F I. See [Origin.everyJoin](extension/TwoEventJoin.lean).

For the copying requirement use l ⊑₀ r[Ω/u] ⊑₀ r[I/u]. In a
diagram with structurally ordered sources and results in the reverse
order it suffices for either path to pass the lambda test. Number
that source uniquely. Give the other source the same names at
matched positions and arbitrary valid names elsewhere. This proves
agreement at common stages at both ends by the one-arm origin test.
At our join this would give agreement of the entire source interval,
contradicting the class difference.

For the threshold, the count at l with no substitution is bounded
by its count at I. Indeed translate every variable one place up
before supplying I. This preserves the interpretations and fixes
the closed top l. At r the count at Ω reaches n+1, hence so does
the count at I. Instantiate the entire chain at I and follow it
along the other path to j. The first crossing from l therefore has
a split operand, split contractum and split whole result, in the
sense of the earlier threshold argument.

### Consequence along one branch

Here is a deduction on paper from the checked lemmas, without a
separate Lean theorem for the infinite branch. Take the sequence
Xᵢ ⊑₀ Zᵢ ⊑₀ Yᵢ of [Track.switches](extension/TwoEventBands.lean).
Each column reduces downwards. Xᵢ reduces also to Yⱼ for i < j
and Xᵢ differs from Zᵢ in ℋ. The same properties hold inside
one nested sequence of child positions, after passing to a tail
at each descent.

Indeed Xᵢ must be solvable. Otherwise Yᵢ₊₁ is unsolvable by the
diagonal and then Xᵢ₊₁ and Zᵢ₊₁ are both unsolvable. Take a tail
on which complete root lengths in X are constant. They also agree
across each row by live structural comparison. Every vertical and
diagonal reduction now splits at an application, since the lengths
tie. A lambda always splits. A variable is impossible. At the first
row of the tail choose a child on which X and Z differ in ℋ. They
continue to differ on that child because each reduces downwards
there. Thus the child diagram has exactly the same properties and
one may repeat. Infinitely many descents enter arguments, since
passing to later rows cannot increase the available head evaluation
bound and passing to a body or operator strictly decreases it, as in
[Depth](extension/TwoEventDepth.lean).

At each such prefix, in every pair of sufficiently late rows i < j,
use the local fork from Xᵢ to Xⱼ and Yⱼ with strict middle Zⱼ.
By [Origin.interval](extension/TwoEventSupply.lean) every serialization
of either subterm reduction must again duplicate an operand containing
a lambda. Also Yⱼ is a common reduct of Xᵢ and Yᵢ, so
[Origin.paired](extension/TwoEventJoin.lean) requires the same
duplication on the list Yᵢ →* Yⱼ. Otherwise the source interval
would agree at a common stage. Finally the diagonal Xᵢ →* Yⱼ
must gain a pair of changes. Maximize the count of alternating
prunings in Xᵢ for the local classes of Xᵢ and Zᵢ, transport to Xⱼ,
and append Zⱼ and Yⱼ. Thus the copying and threshold requirements
coexist on every diagonal here. All these statements concern the
same branch. The initial row from which they hold may grow with
the prefix.

## Growing examples

The [checks](checks/TwoEvent.lean) use `Iteration.sparse` to exclude
the required two D calls even inside the original growing calls.
They also exclude strict two-direction rows of every positive length
with payloads from the original growing rows, the eta and padded calls
at zero, and `RepackedRows.stream`. The last example admits unbounded
selections inside every reduct. The exclusions use proved absence of a
distinct mutually comparable partner. No search cutoff is involved.

There is a direct application of the one-arm theorem too. For each
Boolean choice and every n the path from the padded row n to its
unpadded version (keeping n unchanged) passes the test in arbitrary
contexts. For the padding that uses its argument, the checks take
the outer step first. The next step drops the inserted argument,
which is why the first step still qualifies. Thus the result covers
these reductions even inside a larger program where absence of a
distinct partner for the entire program has not been established.

The common threshold also applies with X = (λz.δ) (call c n),
where δ = λx.x x, c is any of the growing input choices and n arbitrary.
Take F = λu.(λa.λh.h (a a)) (u X). Fire both redexes on both arms.
The I side has a dead child since I X reduces to δ. The upper first
step reverses at I. The duplicated argument u X fails indivisibility
as witnessed by u Ω and substitution of I, but is an atom at Ω.
So the second step reverses at Ω and the cut gives equality.

A separate test uses [Register.hide](extension/Register.lean)
on the pairs (Ω, Ω), (I, Ω), (I, I). Unfold each register n times.
Take P to mean being outside the middle ℋ-class. Both opposite
single-leaf changes with the condition on all proper intermediates
exist at depths at least n. This holds for all n. Projection
excludes comparison of the last term back to the first. Thus the
two signs and arbitrary depth alone do not resolve the return path.

The checks also include a closed growing example in the new class.
Put A₀ = λu k.k u, Aₙ₊₁ = λx.x Aₙ and
G = λs a k.k (a a) (s s (λx.x a)). From G G A₀ one can visit
Aₙ Aₙ for every n. Its complete run takes 2n+1 turns to λk.k A₀.
The no-decrease test excludes a distinct partner for G G A₀ even
though the lengths of these runs are unbounded.

The open test includes the following proper structural comparison
for all growing choices c and indices n. Put G = λh.h (call c n)
and F = λu.(λz.G) (u u Ω). On both sides take just the first step.
The argument I I Ω is unsolvable while u u Ω is solvable. Thus
the results are strictly ordered structurally. On the first list
the copied term is I. On the open list it is u, which contains
no lambda. The open theorem gives F I =ℋ F Ω. Here the outer
erasure also makes equality easy to check directly.

## What a threshold crossing alone cannot decide

The following is a conditional argument on paper. It uses the
[one-redex lemma](paper/FinitePatterns.tex#L1547). Assume there is
a closed nonflat interval L ⊑₀ M ⊑₀ T with L,T in class α and M
in a different class β. Both classes are solvable. One cannot
exclude this situation merely by asserting that a gain between
these classes must always copy a term containing a lambda.

Make a template R(h,k) by following all three terms. Where M
is dead put k applied to the upper subtree. Where L alone is
dead put h applied to the recursively marked middle-to-upper
template. At all other constructors recurse. Choose the parameters
fresh and avoid capture. Thus R(I,I), R(I,Ω), R(Ω,Ω) have classes
α, β, α respectively. In particular the switched-off subterms
are unsolvable under every binder. Write S = R(I,I).

In the paper's code A_S = λw.S* each designated switch I has
the form w (λx.x). Replace just these displays by w h or w k
respectively and abstract h and k outside the resulting code to
obtain U. Then U I I reduces to A_S. Use J = λx.x I as in the
one-redex lemma and take

    (λf g.(λa.(a J)(a I)) (f g g)) U I.

By reducing the two outer binders and U I I first this reduces
to P_S. Every solvable pruning follows this reduction to a
solvable pruning of P_S, so has class α. Now instead contract
just the redex under f and g. This copies the lambda-free
operand f g g. In the result leave the testing copy intact and
consider the computational copy alone. Erasing both occurrences
of g, just the second, or neither gives nested prunings. The
intact test A_S J still returns I by the proof of the one-redex
lemma. The computation supplies I for w, giving
R(Ω,Ω), R(I,Ω), R(I,I) up to ℋ. This single contraction gains
the first pair of changes while copying no lambda. The argument
assumes a strict interval as input. It leaves open the possibility
of a simultaneous witness at the specific threshold of everyJoin.

**Next decisive test.** Use the first threshold gain on the diagonal
of the persistent branch. Track the two differently pruned copies
through the rest of that diagonal and the next vertical reduction.
Can they stay separate from every lambda origin at which a cycle
choice is made on those same projections? The example above does
not provide a returning diagram. The missing argument must use
compatibility across reductions, beyond the presence of a local
gain or a loop in a graph.

## Replay

Use Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
From the repository root with this toolchain on PATH, run sequentially

    export LEAN_NUM_THREADS=1
    python3 scripts/verify_orders.py
    python3 checks/TwoEvent.py

The second command in Python uses the first command's verified standalone
prefix, checks the input hashes, the expanded statements and exact
[axiom sets](checks/TwoEvent.txt), and runs leanchecker both ordinarily
and with `--fresh`. The replay matched 2,259 sets and 297 inputs.
The combined SHA-256 was
`60849849e23ec1647d67ce712a8f0ba65eb07a23e12c9a012085809ed080953c`.
The 285 modules were also compiled separately. The supplement is isolated
from the publication scripts and receipts.
