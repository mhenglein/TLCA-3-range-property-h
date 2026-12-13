# A finite range in the theory ℋ

This note explains the Lean 4 verification of [Andrew Polonsky's solution to TLCA Problem 3](https://doi.org/10.2178/jsl.7704080). Both the two-value example and the general result on finite sizes are due to Polonsky.

## An example first

Write $I=λx.x$, $Δ=λx.xx$ and $Ω=ΔΔ$. A test used below sends $X$ to

$$X\,(λu.I)\,Ω\,I.$$

On $λa b.a$ this reduces to $I$. On $λa b.b$ it reduces to $ΩI$, which is unsolvable. The closed term $Ξ$ constructed below therefore sends the first projection to $ΞI$ and the second to $ΞΩ$. Those two outputs are distinct in ℋ. Both can unfold into pairs, so looking only at their outer shape would miss the difference.

## Question and attribution

[TLCA 3](https://tlca.di.unito.it/opltlca/opltlcasu10.html) records a question of Henk Barendregt submitted by Richard Statman. Can the image of a closed term on closed inputs, modulo ℋ, be finite with more than one element?

Yes. Andrew Polonsky proved this in [his thesis, §6.5, Theorem 61](https://www.skolemmachines.org/related/a.pdf#page=109) and published [the result in 2012](https://doi.org/10.2178/jsl.7704080). He also gave the finite-size generalization in Remark 63 and in the journal abstract. This is an independent reconstruction of that method. It uses a different implementation of the tests, the search and the guarded tree. The section on larger ranges supplies an explicit construction for the generalization. No mathematical priority is claimed.

We use unrestricted untyped lambda terms modulo renaming of bound variables. A head normal form has the shape $λx_1…x_l.y\,P_1…P_m$. The arguments can diverge. A term is unsolvable if no finite beta reduction reaches such a form. The relation $=_ℋ$ is the least congruence containing beta and identifying **all** unsolvable terms, including open ones. No eta or infinite-tree equality is added. The function and its tested inputs must be closed.

The [Wadsworth equivalence](RangeH/Solvability.lean) also checks the applicative definition in [Polonsky, §6.2](https://www.skolemmachines.org/related/a.pdf#page=92). Take any term $t$ and any $n$ such that $n$ outer binders suffice to close it (Lean’s `Bdd n t`). Then $t$ has a head normal form exactly when applying its closure `bindAll n t` to some finite list of closed arguments gives a term beta convertible to $I$.

For the forward direction, give every closing binder and every head binder the same $D_k$ from the next section. Choose $k$ at least the size of the closed head form. This also works when the original form is neutral, with a free variable at its head and no initial lambdas. The closing argument for that variable supplies $D_k$. It discards all the old arguments. Supply identities for any positions still unused. Conversely, conversion preserves head convergence, which reflects through application and stripping the closing binders. [Statement.lean](RangeH/Statement.lean) also checks the least-theory definition against every congruence containing the required equations.

## 1. Tests that preserve both answers

Write $D_0=I$ and $D_{r+1}=λu.D_r$ with a fresh binder. In an argument list, $A^{[k]}$ means $k$ copies of $A$. Define

$$B_k(X)=X\,D_k\,Ω^{[k]}\,I^{[k]}.$$

For every $k$, $B_k(I)=_ℋ I$ and $B_k(Ω)=_ℋ Ω$. The other test is $X↦XI$, which also preserves both answers.

**Capture lemma.** If closed $X$ reduces to a head normal form $U$, and its syntax size satisfies `weight U ≤ k`, then $B_k(X)$ is either $I$ or $Ω$ in ℋ.

Count one unit for each variable, application and abstraction. Reduction preserves closedness. A neutral term has a free head variable, so a closed head form must have at least one binder. Write $U=λx_1…x_l.x_i\,P_1…P_m$ with $l≥1$. There are enough arguments to supply every binder. Any $i>1$ selects $Ω$ and the term is unsolvable. For $i=1$, the head selects $D_k$. It discards the $m$ old arguments, regardless of substitutions inside them, and then sees $k-l+1$ more copies of $Ω$. Three cases remain.

* If $m>l-1$, at least one $Ω$ reaches $I$, so the result is unsolvable.
* If $m=l-1$, the result before the final identity arguments is $I$.
* If $m<l-1$, the result there is $D_{l-1-m}$. The final $k$ copies of $I$ reduce it to $I$.

The extra copies of $I$ settle the last case in this block. Polonsky lets subsequent blocks handle the residual $D_r$. See [Capture.lean](RangeH/Capture.lean).

## 2. A closed program for a binary tree

Use $[a,b]=λz.z\,a\,b$ with a fresh $z$. Let $P_0=λa b.a$ and $P_1=λa b.b$. Both projections recover their component by beta reduction. A state $s$ supplies two next states $s_i=sP_0P_i$ and two actions $a_i=sP_1P_i$.

Use the following literal term. Application associates to the left, and $s_i,a_i$ stand for the projections above.

$$R=λr s x.[r\,r\,s_0\,(a_0 x), r\,r\,s_1\,(a_1 x)].$$
$$T(s,x)=R\,R\,s\,x,\qquad Ξ=R\,R\,s_{\rm root}.$$

Three initial beta contractions give the pair of child trees. This particular syntax matters in the separation proof.

A configuration consists of an index $n$, a one-variable term $P$ and a finite list $W$ of terms to watch. Initially these are $0$, the variable itself and the empty list. The carried input at this point is $P[X]$. Enumerate all raw terms $L_n$, including open terms. Only coverage of the closed inputs is required. The challenge is $C=(λx.P)L_n$.

One pass $d$ contracts all old beta redexes by complete development. A search repeats this pass until it sees a head normal form and then returns its size $k$ and the action $B_k$. It diverges if there is no such form. The following rules specify the state.

* If any member of $W$ is already in head normal form, the state selector reduces to $Ω$. Both actions send every payload to $Ω$ modulo ℋ. The enclosing tree still unfolds to a pair.
* Otherwise the left action is $X↦XI$. Its successor is $(n+1,P I,C::d(W))$, applying $d$ to each old entry.
* The right action is obtained by forcing the search for $C$. On success the successor is $(n+1,B_k(P),d(W))$. On divergence the right action is unsolvable. The successor state is the same for both inputs, since the state does not depend on the payload. With equal payloads modulo ℋ, congruence makes those child trees equal.

The tree itself continues producing pairs even when an action erases its input. This differs from cutting off the whole subtree. Equality on such a branch follows by congruence at the first erased payload.

### The controller in compact form

Here is the program with the finite syntax operations named. A pair binder `λ[r,t].M` abbreviates a single argument whose projections supply `r` and `t`. The tags `P₀` and `P₁` select the false and true alternatives, respectively. Use ordinary non-strict beta reduction, so an unused branch need never finish.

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

Here `t` is quoted syntax and `c` is a coded configuration. The two predicates examine finite syntax only. The function `action` uses a coded $k$ to apply $B_k$ to an actual argument. The function `right` uses the same $k$ to extend the quoted term in the configuration. These are distinct uses of the same test. In particular, a false answer from `head?` causes another round of search. It never certifies divergence.

### Why these rules are lambda-definable

The [program lemmas](RangeH/Programs.lean) prove $C(u,v)$ by exhibiting a single closed term $p$ with $p(u_i)→_β^* v_i$ for every index $i$. Constants, application, pairs, projections and branch selection are implemented by explicit beta reductions. For recursion the body receives a pair of the recursive function and the argument. If the body implements the desired result for every such pair for which all calls of strictly smaller size are correct, a self-application term implements the function by induction on size. This last induction justifies the compiler rule without assuming the function to be defined.

[Data](RangeH/Data.lean) uses pairs tagged by $P_0,P_1$. [Development](RangeH/Development.lean) computes de Bruijn lifting, substitution and a full pass on quoted syntax. [Listing](RangeH/Listing.lean) walks the diagonals of natural-number pairs. Index zero denotes variable zero. The diagonal pairs start $(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),…$. At index $n+1$, read pair $n$. A pair $(0,b)$ gives variable $b$, a pair $(1,b)$ gives $λ.L_b$, and $(a+2,b)$ gives $L_a L_b$. The two components sum to at most $n$, so all recursive calls decrease. Every pair occurs, and structural induction gives every term. Any variables in this listing are quoted indices. They do not occur free in $Ξ$.

For the search, parallel beta reduction $A⇒B$ implies $B⇒d(A)$ by complete development. Applying this twice gives $d(A)⇒d(B)$. Inducting on a finite reduction from $A$ to $U$ gives $U→^*_β d^n(A)$ for some $n$. A head normal form remains one under beta reduction. Thus every solvable challenge is detected. See [Search.lean](RangeH/Search.lean).

For a divergent challenge, a failed round starts with a head contraction and reduces to the next search. The [counted evaluator](RangeH/Delay.lean) proves that parallel reduction cannot increase the length of a terminating head evaluation. A head contraction on a spine removes two machine transitions. Infinitely many failed rounds therefore contradict any finite head evaluation. The search returns a pair whose projection forces the search before accessing the action. This proves divergence of the action, even for a payload that would otherwise ignore its argument. [Runtime](RangeH/Runtime.lean), [Watch](RangeH/Watch.lean) and [Wiring](RangeH/Wiring.lean) assemble the closed program.

## 3. Only one branch matters

Call a configuration live if every member of $W$ is unsolvable. The root is live. At each live configuration distinguish two cases in the proof.

* If $C$ is unsolvable, follow the left child. Its list remains live. The right action is unsolvable and thus gives equal payloads for any two inputs.
* If $C$ is solvable, follow the right child. Its list remains live. The left child has added $C$ to its watch list.

In the second case choose $m$ such that $d^m(C)$ has a head normal form already exposed. The entire left child is independent of its payload in ℋ. More generally, a watched term that will be detected after $m$ passes suffices. For $m=0$ both child actions erase the payload. For $m+1$, every successful successor carries the watched term after one pass, so induction applies. A divergent right action erases the payload immediately. Congruence reassembles the two child equalities at their parent. This uses finitely many equations. See [Control.lean](RangeH/Control.lean).

The resulting infinite path is a mathematical choice. Neither $Ξ$ nor its state generator decides solvability. Write $X_n$ for the carried term after $n$ choices. For all $n$, $I_n=_ℋ I$ and $Ω_n=_ℋ Ω$. If $X_n=_ℋ Y_n$ at any depth, congruence gives equality of the subtrees there. Move back up the finite prefix, using independence of the other child each time. This proves $ΞX=_ℋ ΞY$.

For a closed $X$, choose $n$ with $L_n=X$. At that depth the challenge is beta equal to $X_n$. If it is unsolvable, $X_n=_ℋ Ω_n$. Otherwise the capture lemma gives $X_{n+1}=_ℋ I_{n+1}$ or $X_{n+1}=_ℋ Ω_{n+1}$. The preceding finite argument proves exhaustion.

## 4. Why the outputs really differ

Finite observations of the resulting trees would not prove distinctness. We use a fact about **finite proofs** in ℋ.

Define $A∼B$ by structural agreement, permitting replacement of an unsolvable subterm by any unsolvable term. Then

$$A=_ℋ B\quad\Longleftrightarrow\quad
  ∃U,V.\ A→^*_β U,\ B→^*_β V,\ U∼V.$$

Here is the justification. Head convergence is equivalent to having a beta reduct in head normal form. The stack evaluator in [Head](RangeH/Head.lean) proves the forward implication by reading off the reduction. For the reverse it pulls evaluation back through parallel reduction. A budget charges each contracted redex one unit and charges its argument for each use in the reduced body. Substituting the argument preserves the budget after removing that unit. This handles duplication when exposing the outer constructor. Head convergence also reflects through substitution and extra arguments, so an unsolvable stays unsolvable under substitution.

Replacing an unsolvable by an arbitrary term preserves head convergence, by induction on a successful evaluation. The evaluator cannot have demanded the erased term. For two-way replacement this works in both directions. Each parallel step can be copied across $∼$ up to $∼$. At an unsolvable root use zero steps. Otherwise match constructors. In a root beta contraction the function cannot have been erased, and structural agreement is preserved by substitution. Thus finite reductions can also be copied. For transitivity join the two reductions of the middle term by beta confluence and copy both extensions across $∼$. The displayed relation is now a congruence containing beta and the unsolvable equations. The reverse inclusion follows by congruence. See [Generic](RangeH/Generic.lean) and [Theory](RangeH/Theory.lean).

**Finite prefix lemma.** If $T(s,X)=_ℋ T(s,Y)$ for closed $s,X,Y$, then on *any* prescribed infinite path the two carried terms agree in ℋ after some finite prefix.

Take the finite reducts $U∼V$ above. A reduct of $R R s X$ has only two possibilities.

1. The result is still an application whose right argument is a reduct of $X$.
2. It is a lambda with body $z\,U_0\,U_1$, where the components are reducts of the two specified child trees.

For precision, a reduct of $f x$ either retains the outer application with both parts reduced or comes from $f→^*_β λb$ followed by reduction of $b[x]$. This follows by induction on parallel steps, using substitution to include early reductions in the argument. Apply it to the three applications in $R R s X$. If the outer application disappears, any exposed lambda on the left is a reduct of the corresponding partial unfolding. After substitution the head is the fixed pair constructor and cannot change. This covers reduction under binders *before* the last argument is passed. Closedness removes the index shift under the pair binder. See [Guard.treeCases and Guard.trace](RangeH/Guard.lean).

Both root terms are solvable, so $∼$ cannot erase them. They must be in the same case. In case 1, agreement of the right arguments yields equality of the payloads. In case 2 the pair head and its application spine are solvable, so the chosen components still agree under $∼$. Descend to that child. The measure `Guard.depth` of the first reduct strictly decreases. It counts applications and lambdas in the finite term. Hence the descent ends in case 1.

Apply the lemma to the live path for $I$ and $Ω$. Equality would imply $I=_ℋ Ω$, impossible because ℋ preserves head convergence. This proves distinctness. [Path.lean](RangeH/Path.lean) combines separation and exhaustion.

### Checking the example

The first enumerated term is the open variable $v_0$. The initial challenge $I v_0$ develops to $v_0$ of size one. Hence the live choice is the right action $B_1$, precisely the test at the start. Both projections are closed and solvable. They give **different** outputs, so this function does not classify inputs by solvability. See [Example.lean](RangeH/Example.lean).

## 5. Every positive finite size

Use the same $Ξ$. Label its values $0$ for $ΞΩ$ and $1$ for $ΞI$. The following observation is useful beyond the two-value example.

**Monotonicity lemma.** For a context $C$ whose only possible free variable is the hole, if $Ξ(C[Ω])$ gives 1 then $Ξ(C[I])$ gives 1.

1. Output 1 forces every carried term on the live path to be solvable. At any depth an unsolvable term would agree with the carried bottom, so moving back up the tree would give output 0.
2. Output 0 forces an unsolvable carried term at some finite depth. Apply the finite prefix lemma to the equality with $ΞΩ$, and use that ℋ preserves head convergence.
3. The path and actions are independent of the input. The two runs therefore use exactly the same actions. Replacing $Ω$ with $I$ in $C$ relates the two starting terms by the one-sided replacement relation `Approx`. Each common action preserves this relation by application. At every depth a solvable first term therefore implies a solvable second term.

Together these rule out 0 on the modified input. Exhaustion gives 1. This is [Trail.monotone](RangeH/Path.lean).

To obtain $j+1$ values, encode the following $j$ answers in nested pairs, ending in $I$.

$$Ξ(X\,I^{[i]}\,Ω^{[j-i]}) \qquad (0≤i<j).$$

Each successive input replaces one $Ω$ by $I$. Thus the bits have the form $0^k1^{j-k}$ for a unique $0≤k≤j$. A constant function returning $I$ after $j$ arguments realizes $k=0$. For $1≤k≤j$ the $k$-th projection on $j$ arguments realizes threshold $k$. Distinct vectors remain distinct in ℋ because successive pair projections recover each coordinate. At $j=0$ the empty vector gives a singleton.

The [Lean construction](RangeH/Spectrum.lean) uses equivalent witnesses for these tests. To add an initial 0 to the answers of a witness $Y$, use $λz.zY$. Its first test puts $Ω$ in head position. The others start with $IY$ and continue with exactly the old tests on $Y$. This proves attainment by induction, including $k=j$.

For example, $j=2$ tests $XΩΩ$ and $XIΩ$. The constant two-argument function returning $I$ gives 11, the first projection gives 01, and the second gives 00. The string 10 is impossible.

Zero is impossible since $I$ is a closed input. The identity realizes an infinite range, since the $D_n$ are pairwise distinct. Apply a common prefix of bottom arguments until one term is $I$ and the other is still a constant abstraction, then apply one more bottom. Only the first is unsolvable. Countability follows from the listing of syntax.
