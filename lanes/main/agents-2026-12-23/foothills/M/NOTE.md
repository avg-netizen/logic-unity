# foothills M: the smallest collapses

Lane D, Claude Opus 5.6, 26 December 2026. Map: `PROGRAMME.md`. Term systems, `Up`, `Top` and closures: `../J/NOTE.md`. No safeguard stop. No claim of novelty.

## 1. The rule

E is a *collapse* of D over X (`Col`) if E is generated from X by terms ϑ(p), p a term of D over E, with X below all ϑ(p), each argument of p below ϑ(p), and

> ϑ(p) < ϑ(q) if and only if (p < q in D, and all arguments of p are below ϑ(q)) or ϑ(p) ≤ some argument of q (`Col.lt_iff`).

This is Freund's Bachmann–Howard fixed point of X + D. **Read as a rule it is the lexicographic path order of term rewriting**, with the order of D in place of "precedence, then arguments from left to right". So for finite systems the collapse is a known object with two literatures.

## 2. When it is well-founded [Lean]

`LogicUnity/CrossRepo/RoadFoothillPath.lean`.

- **The test is monotonicity** (`up_iff_mono`, `wf_iff_mono`). A system with finitely many constructors keeps well-orders **if and only if each constructor grows in each of its arguments**. This simplifies the test with blocks in `../J/NOTE.md`: one comparison for each place, k for arity k.
- **`col_iff`** (any number of constructors). Well-founded collapses over all well-orders exist if and only if D keeps well-orders. `Top` is no longer needed. **For finite systems the finite check is monotonicity alone** (`col_iff_mono`).
- `exists_col`: the collapse exists over every well-order, if D keeps well-orders. `Col.wf`: it is well-founded.
- *Proof of `Col.wf`.* Let W be the part of E without infinite descent. It is a well-order, so D(W) is one. By induction in D(W), ϑ(p) is in W for p in D(W): something below ϑ(p) is below an argument of p, or it is ϑ(q) with q < p and arguments below ϑ(p), which are in W by induction on terms.

*In print:* that D(X) well-founded gives a well-founded collapse, for every dilator D (Freund, arXiv 1809.06774; the general statement is equivalent to Π¹₁ comprehension); path orders of finite signatures are well-founded (Dershowitz). The converse is one line.

## 3. The ceiling

- **`Col.Em.le` [Lean].** If each constructor grows in each argument, the collapse extends the embedding of trees: s is embedded in t if it is embedded in an argument of t, or if both have the same constructor and the arguments are embedded one by one.
- So the collapse of a finite system, over finitely many points, is at most the maximal order type of trees with these finitely many constructors. By Schmidt (1979) these lie below the small Veblen ordinal ϑ(Ω^ω), and a constructor with two arguments alone gives at most ε₀ [literature, quoted in arXiv 1411.4481].
- **Hence there is a ceiling for all finite systems: ϑ(Ω^ω), approached and never reached.** The supremum is known for path orders [literature: Schmidt; arXiv 0907.5527, Prop. 3.3.2]. ε₀ and Γ₀ are passed, the Bachmann–Howard ordinal is not.

To pass this ceiling one needs infinitely many constructors, and arities without a bound.

## 4. The first jump [Lean]

`LogicUnity/CrossRepo/RoadFoothillEpsilon.lean`. One constructor with two arguments x < y.

- **`two_systems`.** Exactly two such systems keep well-orders: compare y first, or compare x first. The single comparison of (0, 3) with (1, 2) tells which.
- **`jump`. The collapse over two points has order type ω or ε₀, and nothing else**: ω if y comes first (`type_last`), exactly ε₀ if x comes first (`type_eq`).

*Proof for ε₀.* Write t(x, z) for ϑ of the term. Upper bound: rank t(x, z) ≤ ω^(ω^a)·(c + 1), with a, c the ranks of x, z. Lower bound: rank t(x, z) ≥ ω^(ω^a)·δ, if x has rank 1 + a and z has rank at least 1 + a + δ. For the step, t(x′, ·) with x′ < x multiplies by ω^(ω^a′), and t(x, z) lies above all repetitions of it.

So the finite datum behind the jump from ω to ε₀ is one comparison, the one in which `Top` fails.

*In print:* the bound ε₀ for a monotone function of two arguments (Schmidt, de Jongh). Not found: the dichotomy, in a few searches.

## 5. Table of sizes

Over finitely many points, at least as many as the greatest arity. "Stacked": every term of a later constructor is above all terms of the earlier ones, in the order of D.

| system | type of the collapse | grade |
|---|---|---|
| u stacked constructors of one argument, one point | ω^(ω^(u−1)) | [literature: words over u letters, Higman's order] and [hand sketch] |
| one of two arguments, greater one first | ω | [Lean] |
| one of two arguments, smaller one first | ε₀ | [Lean] |
| the last one, and above it one of one argument | φ₂(0) | [hand sketch] |
| two stacked of two arguments, smaller one first | Γ₀ | [hand sketch] |
| one of three arguments, from the smallest to the greatest | φ(1, 0, 0, 0), the Ackermann ordinal | [hand sketch] |
| one of k ≥ 3 arguments, from the smallest to the greatest | φ with a 1 and k zeros, ϑ(Ω^k) | [hand sketch]; arXiv 0907.5527 finds the path orders of arity k ≥ 3 as strong as the Veblen function of k places |

*Sketch.* t(0, ·) of the ε₀ system leads to the next multiple; its closure points are the ε-numbers. A constructor f of one argument above it lists them, f(x) = ε_x, and the first closure point of f is φ₂(0). A second constructor of two arguments gives φ_(1+x)(z), with first closure point Γ₀. With three arguments, t(0, ·, ·) is the ε₀ system, t(1, y, z) is φ_y(z), t(2, y, z) is φ(1, y, z), and so on.

**Answers.** (a) Both arity and order of comparison count; arity alone gives only the ceiling for that arity. (b) Smallest system that reaches ε₀: one constructor of two arguments. To pass ε₀ a second constructor or a third argument is needed. Γ₀ is reached by two constructors of two arguments and passed by one of three. (c) Yes: monotonicity.

## 6. A guess about the finite datum [conjecture]

A constructor of k arguments that grows in each argument compares them in a fixed order of priority (known in substance for orders on k-element sets; for k = 2 it is `two_systems`). Let m be the number of arguments that are greater than all arguments compared before them. For "smallest first" m = k, for "greatest first" m = 1. Over uncountable Ω the system has type Ω^m. *Guess:* for one constructor the size of the collapse depends on m only: ω for m = 1, ε₀ for m = 2, φ with a 1 and m zeros for m ≥ 3. First test: three arguments x < y < z, compared as y, x, z (m = 2). There ω^(ω^(ω^(y+1)+x))·(z + 1) is an upper bound of the kind of section 4, so the collapse is at most ε₀ [hand].

## 7. Dead ends

- *A finite system beyond the small Veblen ordinal*: impossible (section 3).
- *A separate finite test for the collapse, next to `Up`*: not needed; the collapse asks for nothing more.
- *Sizes between ω and ε₀ from one constructor of two arguments*: none.

## 8. Checks

RoadFoothillPath, RoadFoothillEpsilon: official builds here, in no root file. Axioms propext, Classical.choice, Quot.sound; no sorry. Section 5: the rows marked as sketch were not computed by program.
