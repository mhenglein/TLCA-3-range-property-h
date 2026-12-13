# Program notes for the Lean verification

Read the [verification paper](paper/TLCA3.pdf) for the mathematical proof and the [working paper](paper/FinitePatterns.pdf#page=7) for the examples without joins and [without meets](paper/FinitePatterns.pdf#page=10). This note collects implementation details for readers of the Lean modules. The [earlier full Markdown exposition](https://github.com/mhenglein/TLCA-3-range-property-h/blob/9c3b5644f50634420b5b8880ad0e26691b51eae9/Proof.md) is preserved in the project history.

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

## Reading the original modules

- [Syntax and substitution](RangeH/Syntax.lean), [head evaluation](RangeH/Head.lean) and [applicative solvability](RangeH/Solvability.lean) connect the de Bruijn representation to the usual closed-input question. In the reverse direction of head convergence, the evaluation budget charges each contracted redex and counts each use of its argument. This accounts for duplication.
- [Programs](RangeH/Programs.lean) proves a compilation judgment `C u v` by providing a closed term taking every `u i` to `v i` by finite beta reduction. Its recursion principle assumes correctness only for smaller calls. [Data](RangeH/Data.lean), [Development](RangeH/Development.lean) and [Listing](RangeH/Listing.lean) implement the codes, complete development and enumeration of raw terms.
- [Search](RangeH/Search.lean) and [Delay](RangeH/Delay.lean) justify finding a head form and divergence on failure. [Control](RangeH/Control.lean) and [Wiring](RangeH/Wiring.lean) connect the live path to the program.
- [Theory](RangeH/Theory.lean), [Generic](RangeH/Generic.lean) and [Guard](RangeH/Guard.lean) give finite certificates for equality and the finite-prefix lemma. [Path](RangeH/Path.lean) proves that agreement at any stage suffices. It also proves `Trail.monotone` by preserving head convergence in the two runs at each depth.
- In [Example](RangeH/Example.lean), the first listing entry is a variable. Applying the identity exposes that variable of size one. The first action therefore tests `X (λu.I) Ω I`. The two projections are both solvable and give different answers. This distinguishes the classifier from a test of solvability.
- [Spectrum](RangeH/Spectrum.lean) realizes the thresholds by induction. To prepend a zero to the vector realized by `Y`, use `λz.z Y`. The first test puts Ω at the head. Each later one starts with `I Y` and continues with an old test.

[Contracts](checks/Contracts.lean) records the public statements. The [original Lean entry point](RangeH.lean) imports the modular development. Run `lake build RangeH` to check it incrementally.
