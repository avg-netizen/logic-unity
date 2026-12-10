# LU-A-Q14 · Mixed tops above the Γ₀ gadget

10 December 2026. Track A, Astra A5.

**PROVED.** The nine-row pattern whose marker has one local K followed by two ordinary leaves has rank equal to the first common fixed point of all the bases indexed below ω². A marker with two local K children and a closing leaf under the unit has the rank of the least positive ordinal z fixed by every base indexed below z. Both witnesses have nine raw rows. Their standard readings are **φ(ω²,0,0)** and **φ(1,0,0,0)**. The reflection oracle displays **ϑ(ϑ₁(Ω₁ + 2))** and **ϑ(ϑ₁(Ω₁·2))**, read **ϑ(Ω²·ω²)** and **ϑ(Ω³)**. The comparison with the oracle's collapsing function is a notation reading. [First witness](../../../lean/LogicUnity/Lanes/AstraA5/MixedRows.lean) · [Second witness](../../../lean/LogicUnity/Lanes/AstraA5/SecondGadget.lean) · [Oracle outputs](oracle.json)

## Which rows represent a top

Let G have b ≤₁ c = b+a, with a reaching the top. Give b exponent 0, the next indecomposable d exponent 1, the next e exponent 2, and so on. Write the top as high summands in nonincreasing order followed by j copies of a. Let x=j except when the high part is a single b, in which case x=j−1. These inputs have a nonempty high part and reach at least c.

Every pattern in the table starts with the two base rows and N(0), N(3), C(3,4). Write T for T(3,4,5), K for the copy reading that triple under the indicated marker, and L for N(5). Brackets list children in row order. In particular, each N in T[K,N,N] has parent 6. Write V_f(i,s) for `veblenWith f i s`, Df(i)=V_f(i,0), and F₀(s)=ω^s. The remaining F bases are specified below.

| Reflection top or extra arc | Rows after the common prefix | Total rows | Intrinsic raw rank, proved | Standard reading |
|---|---|---:|---|---|
| d | T[K,N] | 8 | F_ω(0) = Λ | φ(ω,0,0) |
| d+a | T[K,N] T L | 10 | $V_{F_\omega}(1,0)$ | φ(ω,1,0) |
| d+b | T[K,N] T[K] L | 11 | $V_{D F_\omega}(1,0)$ | φ(ω+1,0,0) |
| e, with d<e indecomposable | T[K,N,N] | 9 | $F_{\omega^2}(0)$ | φ(ω²,0,0) |
| e+d+b+a | T[K,N,N] T[K,N] T[K] T L | 16 | $V_{F_{\omega^2+\omega+1}}(2,0)$ | φ(ω²+ω+1,1,0) |
| Second gadget, d ≤₁ e=d+a | T[K,K] L | 9 | least z>0 with F_j(z)=z for every j<z | φ(1,0,0,0) |

**PROVED.** For every nonempty finite list of exponents, emit T[K,N,…,N] with e leaves per exponent e, then x bare T rows. Close with L if x>0 or the last exponent is zero. If τ is the ordinal sum of the powers ω^e, `raw_translated` gives the exact rank `ternary τ x 0`. The proof also covers lists outside Cantor order. `open_code` and `closed_code` identify the encodings for the whole family with independent lists of raw rows, including the step and the newly assigned parent address on every K. [Uniform translation and four literal witnesses](../../../lean/LogicUnity/Lanes/AstraA5/Translation.lean) · [Raw encoder equalities](../../../lean/LogicUnity/Lanes/AstraA5/RawEncoding.lean)

In particular d+b reads **ϑ(Ω²·(ω+1))**. At d+a the oracle instead gives ϑ(ϑ₁(Ω₁+1)+Ω₁), read **ϑ(Ω²·ω+Ω)**. The raw order proved in Lean is

$$
  \Theta < r(d+a) < r(d+b) < r(e) < r(\text{second gadget}) < r(Q').
$$

Here Θ=Λ^ω is the earlier nine-row endpoint. Q′ is the earlier pattern with one ordinary child *inside* K. Each rank in this chain exists. [Strict inequalities and fundamental sequences](../../../lean/LogicUnity/Lanes/AstraA5/Sequences.lean) · [Existing Q′ rank](../../../lean/LogicUnity/Lanes/AstraA3/TwoMarkers.lean)

## Intrinsic calibration

**PROVED.** Define $F_{a+1}=D F_a$. At a nonzero limit l, F_l enumerates in increasing order the common fixed points of all F_j for j<l. For finite n these are the existing bases `scale n`. F_ω is exactly the earlier `lambdaFamily`. In particular F_ω(0)=Λ. [Base hierarchy](../../../lean/LogicUnity/Lanes/AstraA5/Levels.lean) · [Identification at ω](../../../lean/LogicUnity/Lanes/AstraA5/Calibration.lean)

Let g₀(s)=s+ω^s, and let P(g)(s)=MH(g,ω^(ω^s))(s) be the existing pending-marker operation. Define G_a by a-fold iteration of P on g₀, taking pointwise suprema at limits. The body T[K,N,…,N] iterates P for ω^e stages on the entire incoming forest operation. Composition adds the stage indices in row order. At a limit l, G_l(s) is the **least common fixed point strictly above s** of the F_j for j<l. In particular G_l(0)=F_l(0). Removing the last leaf of a height-e+1 marker under E(m) repeats the complete height-e marker 2^m times. For the e witness, its mth child has exact rank $F_{\omega\cdot 2^m}(0)$, for every m. Their positive-m supremum gives the nine-row rank. [Operator and literal E rule](../../../lean/LogicUnity/Lanes/AstraA5/MixedRows.lean) · [Child ranks](../../../lean/LogicUnity/Lanes/AstraA5/Sequences.lean)

There is a shift at limit high coefficients. At a successor τ, G_τ already calibrates F_τ, which means that the supremum of the finite G_τ-iterates from s is the next F_τ-fixed point above s. At a limit τ, G_τ steps in the range of F_τ. One ordinary marker ΔG_τ then calibrates F_τ, and P(ΔG_τ)=P(G_τ). This gives the three intrinsic cases.

| High coefficient τ | Low count x | Rank |
|---|---:|---|
| Successor | any x | $V_{F_\tau}(1+x,0)$ |
| Limit | 0 | F_τ(0) |
| Limit | positive x | $V_{F_\tau}(x,0)$ |

The calibration holds for arbitrary ordinal stages. In the limit proof, later successor stages supply points fixed by any prescribed earlier F_j. Normality gives the fixed-point equation at the supremum. Any common fixed point above the starting argument bounds every approximant. [Transfinite proof](../../../lean/LogicUnity/Lanes/AstraA5/Calibration.lean)

**PROVED.** For the second gadget put $U(s)=G_{\omega^{\omega^s}}(s)$. Its row T[K,K] supplies U. The closing L takes the supremum of the finite iterates of U. From any s this is the least z>s satisfying F_j(z)=z for every j<z. Indeed the iterate indices eventually exceed each j below their supremum. Conversely, below a positive joint fixed point z, both ω^(ω^s) and $F_{\omega^{\omega^s}}(s+1)$ are strictly below z and the latter bounds U(s). The literal E(m) child has 2^m successive units on the same owner and rank $\omega^{\omega^{U^{(2^m)}(0)}}$, where the superscript on U denotes iteration. [Least-point theorem](../../../lean/LogicUnity/Lanes/AstraA5/SecondGadget.lean) · [Literal children](../../../lean/LogicUnity/Lanes/AstraA5/Sequences.lean)

The continuation with top d+b·q+a·j above the second gadget also has an exact rank for every q and j for which the top reaches d+a. Put x=j for q>0 and x=j−1 for q=0. Use T[K,K], then q single-K markers, x bare markers, and L. With H(a)=G_a(0), its rank is $V_{D^q H}(1+x,0)$, where D^q is finite iteration. H is normal, and its fixed points are exactly the positive z fixed by F_j for all j<z. This continuation uses only one two-K marker in the unit. [Second-gadget tails](../../../lean/LogicUnity/Lanes/AstraA5/SecondTails.lean)

**Standard-notation reading.** The local function `ternary` satisfies the three finite-arity Veblen clauses. Its zero outer slice is binary Veblen. A positive inner index enumerates common fixed points of the preceding inner slices. A positive outer index at inner index zero enumerates common fixed points of the diagonals of the preceding outer slices. Lean proves these range equations and normality in the enumeration argument. It also proves that the second-gadget rank is the least fixed point of z ↦ ternary(z,0,0), the defining clause for the four-place reading φ(1,0,0,0). Ranzi and Strahm give this convention in Definition 5.2. The additional identification with the private oracle's ϑ is the A-R35/A-R36 reading. [Checked range clauses](../../../lean/LogicUnity/Lanes/AstraA5/Ternary.lean) · [Ranzi and Strahm, §5.1](https://home.inf.unibe.ch/ltg/publications/2016/rast16.pdf#page=22) · [A-R35 notation](../../../tracks/A-reflection-algebra/notes/A-R35.md)

## What K copies

**REFUTED.** Moving the e leaves before K gives the wrong high-summand rule. At an empty owner T[N,…,N,K] in terminal position has exact rank φ(ω^(e+1),0)<Γ₀. Its M image has e+1 ordinary sibling leaves. With arbitrary preceding marker body and arbitrary captured owner items i, terminal K materializes an ordinary node carrying the complete i. Thus a captured earlier unit can carry its marker and that marker's children into the copy. The scoped check includes an owner containing T[K,N,N]. [General M equation and reversed rank](../../../lean/LogicUnity/Lanes/AstraA5/Translation.lean) · [Executed controls](check_rows.py)

**REFUTED.** Giving the leaves to K itself also fails as the rule for d, e, or the second gadget. Inside K the last leaf makes E(m) repeat the K *with its remaining descendants*. The external triple and marker parent stay fixed while internal row addresses shift. Lean proves this E equation for any truncated descendant word. One leaf gives Q′ exactly. For any positive number of such leaves Q′ is a stable prefix, so every existing rank is at least r(Q′). Existence for two or more leaves inside K is a separate open question here. [Subtree copying and lower bound](../../../lean/LogicUnity/Lanes/AstraA5/CopyPlacement.lean)

## Reflection calculation

Let W_e=ϑ₁(Ω₁+e), with W₀=ϑ₁(Ω₁). For the first-gadget shape the predicted *display* is ϑ(Σ W_e + Ω₁·x). For the second-gadget tail it is ϑ(ϑ₁(Ω₁·2)+W₀·q+Ω₁·x). These are term formulas in the oracle's own notation.

**PROVED by direct calculation for the pure realization equations on canonical decoded inputs.** The following calculation concerns the return term for a in the sibling implementation of Wilken's algorithm. It starts after decoding and uses finite induction on the number of intervening indecomposables. Its scope excludes claims about the WASM simplifier on arbitrary presentations. [Realization, arithmetic, and inverse index shift](../../../../inverse/samuel-allen-alexander/poralUI/web/theta.js) · [Wilken, *Assignment of ordinals to patterns of resemblance*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/assignment-of-ordinals-to-patterns-of-resemblance/C753F35BA82970E700F2669857624312)

1. The inserted isolated point supplies the outer parameter 1. The last root is a, and b is an immediate indecomposable above it. Outer Case 3 therefore evaluates the interior in the auxiliary system. Write t for its base term ϑ₀(0). In that system a has value t. Finite numerals there are lifted parameters.
2. For b ≤₁ b+a the inner call uses Case 2. Its tail is t and its preceding star is t. In `lemma58` the zero-head comparison is equality, and `omegaExp(t)=t` in this auxiliary system. Hence b is assigned B=ϑ₀(t), and c has the component list B,t. For the next indecomposable Case 1 applies `timesOmega` to the leading B of c. It gives ϑ₀(t+1). Inductively the high indecomposable of exponent e has term ϑ₀(t+e). Here `logend` on that leading term is t+t+e, adding one increments the finite part, and `omegaExp` strips the first t.
3. In the outer loop over immediate nodes, c lies under b's arc and is skipped. Each subsequent independent indecomposable resets the accumulator to its value. A final sum adds the left difference from the preceding node. When that node is the greatest high indecomposable, this reconstructs the entire sum. If the preceding node is c, the accumulator is B. For a single b, subtracting the component list B,t removes one trailing a. For two or more b's, only the initial B cancels and the accumulator restores it. The endpoint c itself leaves accumulator B. This gives exactly x.
4. The accumulator consists of the high terms and x copies of t, with no top-level lifted components. `iotaInv` sends t to Ω₁, preserves the lifted numerals, and sends ϑ₀(t+e) to W_e. Outer `lemma58` with preceding star 1, this positive high argument and empty low tail returns its ϑ₀-term. `tUp` on the auxiliary base returns that answer as the value of a.
5. For d ≤₁ d+a, inner Case 2 starts over c, whose star is B. In `lemma58` the previous low argument of B is t, and the new tail contributes another ω^t=t. Thus d is ϑ₀(t+t). The outer immediate-node loop skips d+a, and `iotaInv` sends d to ϑ₁(Ω₁·2). At a later top with one d, the same left-difference calculation removes one a exactly when q=0. This yields the second formula.

**EXECUTED.** All 523 distinct canonical inputs normalized to themselves. PORAL realized and verified every one, and every display equalled the independently constructed term formula. The first 499 cover all nonempty Cantor lists of at most four high summands, exponents 0–4 and j=0–3, with the unreachable top b excluded. Of these, 208 mix b with a higher indecomposable and 363 contain both a higher indecomposable and a trailing a. The remaining 24 cover the second gadget with q,j=0–4 and q+j>0. The old six-node census contains the focal d, d+a, d+b and e witnesses at exactly the inputs tested here. [Read-only oracle driver](oracle.mjs) · [Inputs and exact displays](oracle.json) · [Six-node census](../../../tracks/A-reflection-algebra/results/poral_census6.json)

**EXECUTED.** For the same 523 translations, the scoped term and its literal row encoding round-tripped. For every m=0,…,4, the actual `blp.E` and `scoped_terms.step` agreed with the predicted output including every step and address, 2,615 E equalities in total. The largest child had 452 raw rows. Six captured owners, five leaf counts and three preceding forests supplied an additional 90 M and 450 E placement controls. The rank definition takes the supremum over positive m. The Lean proofs establish cofinality there. [Executable row checks](check_rows.py) · [Original scoped term dictionary](../A-pending/scoped_terms.py) · [Counts, census matches and literal examples](row-checks.json)

**CONJECTURE for the two-system identification.** On this fragment, Wilken's interpreted collapse values equal the intrinsic raw ranks above. The row proof and the canonical oracle-term calculation give the two sides separately. A verified canonical top whose interpreted ϑ-value differs from its specified common-fixed-point ordinal falsifies the identification. A normalized presentation of the claimed shape giving a different display also falsifies invariance under that presentation.

## Reproduction

Run from the repository root. The Lean wrapper compiles only the ten AstraA5 modules, reads previously built dependencies, and writes its compilation products inside this lane. All ten modules compiled with zero errors or warnings. Each ends with axiom checks. The 39 printed declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`, or subsets. [Verification log](verified-build.log)

```bash
node lanes/astra/A-mixed/oracle.mjs
source ~/.local/share/python-env/bin/activate
python -B lanes/astra/A-mixed/check_rows.py
bash lanes/astra/A-mixed/check-lean.sh Levels Calibration MixedRows SecondGadget \
  Ternary Translation Sequences CopyPlacement SecondTails RawEncoding
```
