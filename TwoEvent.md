# The two-event question

Research handoff based on main `1234cf9`. The equality question is open.
This note concerns the order on the original ℋ-classes. Andrew Polonsky
solved TLCA Problem 3 about sizes of ranges.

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

## Growing examples

The [checks](checks/TwoEvent.lean) use `Iteration.sparse` to exclude
the required two D calls even inside the original growing calls.
They also exclude strict two-direction rows of every positive length
with payloads from the original growing rows, the eta and padded calls
at zero, and `RepackedRows.stream`. The last example admits unbounded
selections inside every reduct. The exclusions use proved absence of a
distinct mutually comparable partner. No search cutoff is involved.

## Replay

Use Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
From the repository root with this toolchain on PATH, run sequentially

    export LEAN_NUM_THREADS=1
    python3 scripts/verify_orders.py
    python3 checks/TwoEvent.py

The second command in Python uses the first command's verified standalone
prefix, checks the input hashes, the expanded statements and exact
[axiom sets](checks/TwoEvent.txt), and runs leanchecker both ordinarily
and with `--fresh`. At `4f3d57d` this matched 1,770 sets and 236 inputs.
The combined SHA-256 was
`26a2e0d98beec03ebf9876881323e55acbc961f11e5fd57d312464a8e4731486`.
The modules were also compiled separately. The supplement is isolated
from the publication scripts and receipts.
