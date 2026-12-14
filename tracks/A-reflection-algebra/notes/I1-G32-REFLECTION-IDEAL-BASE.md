# G32: a reflection cardinal suffices for the full base

This lowers the known assumption for the particular canonical-triangle
route of [the marked-cut argument](I1-G32-MARKS-FROM-TRIANGLES.md).
It does not claim that the assumption is necessary, or a proof of
the full twoLeaf certificate or general I-1.

## 1. A normal ideal can replace full stationary reflection

Let λ be regular uncountable, R the regular uncountable cardinals
below λ, and I a proper normal ideal extending the nonstationary
ideal and concentrating on R. Suppose that for every I-positive S,
its stationary trace `{y∈R : S∩y is stationary in y}` is also
I-positive. Let P(x,y) be the global long-pair relation for the
canonical T, and let C_y be the club of P predecessors below
each y∈R, as constructed in the global-port argument.

Maintain a finite list K of points already chosen and let
S = `{y∈R : P(x,y) for all x∈K}`. Initially S=R, which is
I-positive. For every y in the trace of S choose x(y)∈S∩y∩C_y.
This is possible by stationarity at the regular y. The fixed
x(y) is above all of K. Moreover P(x(y),y) and port fusion
put y back in S, even though the trace was not assumed to
be contained in S. Normality gives an I-positive fiber on
which x(y)=x. The new candidate set
`{y∈S : P(x,y)}` contains that fiber and is I-positive.
Recur countably often. The resulting increasing port clique
is an ordered triangle clique, and the previous cut argument
constructs the full two-row base at its supremum.

Lean checks the diagonal-union form of the normal-ideal step
and the whole countable recursion in ReflectionPortTrace.
The final endpoint takes the supremum of the actual sequence
of ordinals and produces the two-row certificate; it does not
take a full base or any chart as a premise. The ideal and its
stationarity property are still set-theoretic inputs, not
objects constructed by the Lean theorem.

## 2. Apply this in L, then bring back the finite certificate

A reflection cardinal in the sense of
[Mekler–Shelah, §2 and Theorem 3](https://shelah.logic.at/files/95357/367.pdf)
is also a reflection cardinal in L. In L the reflection ideal
concentrates on strongly inaccessible cardinals, as used in
their Theorem 7. Thus inside L this ideal satisfies the restricted
trace hypothesis above. Corollary 5 locates the consistency
strength of a reflection cardinal strictly below that of a
weakly compact cardinal.

The canonical triple relation T is absolute between L and V.
Induct on the ordinal top. The earlier triples agree by
induction and the defining tests only quantify over finite
sets of ordinal points and their finite image assignments.
Such finite sets and assignments belong to both universes.
There is no need for stationary sets, clubs, or the ideal in L
to remain stationary or positive in V. The chosen L-sequence
remains increasing and each of its T facts is still true in V.
Apply the base constructor in V. The result is conditional on
one reflection cardinal and still contains no additional
higher-step rows.

The proof cannot be replaced by the bare club-predecessor
condition and transitivity: at a least weakly Mahlo cardinal,
the abstract relation “x<y, x nonregular, y regular” has the
club-predecessor property at every uncountable regular y below
it, but not even a two-edge chain. This is not a counterexample
to the canonical T and gives no lower bound on its strength.
