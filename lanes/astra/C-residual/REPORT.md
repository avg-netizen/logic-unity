# Track C · Real matrix interpretations of dimension three

**PROVED. The answer to LU-C-Q5′ is no.** If a real `MatrixInterp 3` has first diagonal entries at least one and weakly orients all eleven rules, it strictly orients none. This includes the entire residual region where the determinant and sum of principal minors of the leading block of `f` are negative.

The theorem is `LogicUnity.Lanes.AstraC2.dim3_no_strict`. The targeted Lake build succeeded. The theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. Every path and arithmetic certificate used in it is replayed by Lean. [Final theorem and integer certificate](../../../lean/LogicUnity/Lanes/AstraC2/NoStrict.lean)

```lean
theorem dim3_no_strict (I : MatrixInterp 3)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients) :
    ∀ r, ¬ I.StrictlyOrients r
```

The proof assumes that some rule is strict. It obtains invertibility of the five leading digit blocks, then shows that the top-right value of a binary word of any fixed length is a polynomial of degree at most three in its bits. An integer certificate on eight-bit words contradicts this bound. The certificate uses comparisons among words of the same length.

## 1. Where a digit rule can lose weight

**PROVED.** Write `P = D_f + D_t`, `Q = D_0 + D_1 + D_2`, and `S = P + Q`, initially using the full matrices. Summing the six entrywise digit-rule gaps gives `PS − SP`. Each ordered pair of a ternary and a binary digit occurs once on the right of the six rules. Cyclicity gives
`tr((PS − SP) S^k) = 0` for every natural `k`. Every summand is nonnegative. If `(S^k)_{ji} > 0`, each digit-rule gap at `(i,j)` is therefore zero. Taking `k = 0` gives equality on every diagonal. [DigitBalance.lean](../../../lean/LogicUnity/Lanes/AstraC2/DigitBalance.lean)

Now use leading 3 × 3 blocks. Write `C(A)` for the matrix obtained by keeping entries inside strongly connected components of the union of digit supports. On matrices supported on the reachability relation, this operation preserves products. A path that starts and ends in one component stays there. It also preserves the characteristic polynomial. In the determinant expansion of the characteristic matrix, a nonzero permutation term follows closed walks. The six digit relations become exact after applying `C`. These statements hold in every dimension. Lean names include `digit_eq_of_return`, `component_mul`, `component_charpoly`, and `component_relations`. [Components.lean](../../../lean/LogicUnity/Lanes/AstraC2/Components.lean)

## 2. Nine paths force ternary 2 to be invertible

My working conjecture was that strictness forces the ternary-2 leading block to have rank three. An exact weak interpretation with a singular ternary-2 block and a positive top-right gap would have falsified it. The following certificate settles the conjecture.

**PROVED.** Take the three marked prefixes `◁2`, `◁f2`, and `◁tf2`, representing 5, 8, and 20. Form a 3 × 3 matrix whose rows are the first three entries of their first rows. All three row vectors have positive first coordinate. All three factor on the right through the leading block of ternary 2.

In the table a suffix label `a` means the binary expansion of `a` after its leading 1, followed by ▷. In each row compare suffix `a` with suffix `b` after each of the three prefixes. The arrows are derivations between the corresponding mixed words, labeled by their values as integers. Parentheses give rewrite counts.

| Suffixes (a, b) | Prefix 5 | Prefix 8 | Prefix 20 | Row isolated |
|---|---|---|---|---|
| (9, 94) | 41 → 350 (88) | 542 → 65 (50) | 1310 → 161 (180) | 5 |
| (15, 183) | 695 → 47 (75) | 71 → 1079 (192) | 2615 → 167 (484) | 8 |
| (7, 60) | 188 → 23 (325) | 284 → 35 (324) | 83 → 668 (139) | 20 |

Every one of the nine paths uses all eleven rules. The value differences in each row of the table are strictly positive at the isolated prefix and strictly negative at the other two. Subtracting the two suffix columns cancels the affine coordinate, so these signs come from a linear functional on the three prefix rows.

A dependence among the three prefix rows would have coefficients of both signs, since their first coordinates are positive. After an overall sign change there is just one positive coefficient. The functional isolating that row makes the weighted sum strictly positive, contradicting the dependence. Thus the prefix matrix has rank three and so does its right factor, the leading block of ternary 2. Lean names are `rank_path_signs` and `strict_two_nonsingular`. [RankPaths.lean](../../../lean/LogicUnity/Lanes/AstraC2/RankPaths.lean) · [FullRank.lean](../../../lean/LogicUnity/Lanes/AstraC2/FullRank.lean)

For the compressed blocks write `F,T,A,B,C` for binary `f,t` and ternary `0,1,2`, respectively. The earlier `dim3_strict_residual` gives `det F < 0`. The relation `FC = BF` makes `B,C` similar. Characteristic polynomial preservation transfers invertibility of ternary 2 to both. Taking determinants of `TB = CF` and `FB = AT` gives `det T = det F` and `det A = det B`. Thus all five original leading blocks and all five compressed blocks are invertible. This is `strict_all_nonsingular`. The proof uses the negative determinant from the earlier lane. It needs no classification of the real eigenvalues of `F`. [Radix.lean](../../../lean/LogicUnity/Lanes/AstraC2/Radix.lean)

## 3. Three occurrences of the binary difference

**PROVED.** Set `X = F⁻¹T` on the compressed blocks. The six exact relations yield
`T = FX`, `B = AX`, `C = AX²`, `XF = FX²`, and `XA = AX³`. For example, `FA = AF` and `FB = AT` give `B = AX`. Then `TBX = CFX = CT = TC` gives `BX = C`. Substitution in the remaining identities gives the two power relations. Lean checks this algebra in `radix_translation`.

Consequently `X` is similar to its square and cube. It has determinant 1. Let `u = tr X` and let `v` be the sum of its principal 2 × 2 minors. Equality of traces gives `u² − 2v = u` and `u³ − 3uv + 3 = u`. Eliminating `v` gives `(u − 3)(u² + 2) = 0`. Over the reals this forces `u = v = 3`. Cayley–Hamilton gives `(X − I)³ = 0`. This dimension-three step is `translation_unipotent`. [Unipotent.lean](../../../lean/LogicUnity/Lanes/AstraC2/Unipotent.lean)

Return to the **original** leading blocks. Write `F₀ = leading(f)`, `E = leading(t) − F₀`, and `B(k) = F₀^k E`. Then
`B(a) B(b) B(c) = 0` for every `a,b,c ≥ 0`, including zero exponents. The lifting argument is important because differences between components can survive compression.

1. On compressed blocks put `Y = X − I`. The relation `YF = F(X+I)Y` implies that `F` preserves each kernel of `Y^j`. The compressed difference `FY` lowers this filtration by one. Since `Y³ = 0`, any product of three compressed `B(k)` vanishes.
2. An original triple therefore has nonzero entries only on forward paths with no return path. Three such triples in succession would require four distinct states. All products of nine original blocks vanish.
3. Let `K₀ = 0` and `K_{j+1} = ⋂ₖ B(k)⁻¹(K_j)`, with inverse image here. These subspaces increase. Equality at any step propagates to every later step, and `K₉` is the whole space. Dimension three forces `K₃` to be the whole space already.

Lean checks the resulting identity in `strict_three_differences`. [Nilpotence.lean](../../../lean/LogicUnity/Lanes/AstraC2/Nilpotence.lean)

For the full affine matrices, the difference `D_t − D_f` has bottom row zero. In any term of the binary expansion with four occurrences of this difference, the product before the fourth has leading block zero by the three-factor identity and has bottom row zero. After intervening copies of `D_f`, only its last column can remain. The fourth difference kills it. Expanding a binary digit as `D_f + bit · (D_t − D_f)` therefore gives a multilinear polynomial of degree at most three for the marked value at every fixed length. Lean names are `four_differences_zero` and `no_strict_of_cubic_moments`. [BitPolynomial.lean](../../../lean/LogicUnity/Lanes/AstraC2/BitPolynomial.lean)

## 4. The eight-bit contradiction

**PROVED.** The certificate consists of 93 weighted derivations between canonical binary words for integers in [256, 511]. Each word has eight bits after the implicit leading 1. For each subset of at most three of those positions, the total weight whose **source** has a 1 in all selected positions equals the corresponding **target** weight. Lean checks all 93 such subsets, including the empty set. Thus every polynomial of degree at most three has equal weighted sums at the two ends.

All weights are positive integers. Every derivation weakly decreases value and at least one uses every rule. A strict rule would therefore make the weighted source sum strictly larger. This contradicts polynomial balance. `dim3_no_strict` applies this argument with the repository's own definitions of weak and strict orientation. [Integer weights](bit_moments.json) · [Lean replay](../../../lean/LogicUnity/Lanes/AstraC2/NoStrict.lean)

**EXECUTED.** For length eight, the candidate generator considered 213 edges linking a number to the next number of the same bit length on its accelerated orbit. A linear program nominated a support. Exact integer nullspace arithmetic recovered the weights, then integer code checked every moment. The selected paths total 2,027 rewrites, 14 paths use every rule, and the weights sum to 49,654,641,162,842,149,243. The Lean proof independently recomputes the endpoint balances and checks each word path. [Support search](moment_probe.py) · [Exact certificate verifier](moment_certificate.py) · [Lean generator](moment_lean.py)

## An intermediate reduction and the obstruction it left

**PROVED.** Before the three-factor identity, four comparisons already excluded the case in which all six original leading-block digit relations were exact and ternary 1 was invertible. For the equal-length binary prefixes 40, 41, 44, 62, compare an empty suffix with `tt`, followed in both cases by ▷. The paths are 163 → 40, 41 → 167, 179 → 44, and 62 → 251. Their lengths are 38, 137, 39, and 139. In this case the prefix matrix is `F⁵ X^m`, where `m` is the prefix value minus 32. Since `(X−I)³ = 0`, each suffix difference is quadratic in `m`. The coefficients 189, −264, 77, −2 annihilate all quadratics at 8, 9, 12, 30. The paths force the opposite strict inequality. This proves `no_strict_of_linear_radix` and `strict_residual_split`. [Residual.lean](../../../lean/LogicUnity/Lanes/AstraC2/Residual.lean) · [PrefixPaths.lean](../../../lean/LogicUnity/Lanes/AstraC2/PrefixPaths.lean)

Compression alone loses the one-way entries and the affine translations; it cannot transfer that four-prefix identity to an arbitrary interpretation. The common-kernel argument and the cubic moment certificate handle both effects. The earlier weak example with negative minors and determinant is compatible with the conclusion because it has no strict rule.

## Replay and exploratory runs

From the repository root, the complete build is

```sh
cd lean && lake build LogicUnity.Lanes.AstraC2.NoStrict
```

The target and its ten new dependency modules build successfully. All exported theorem names in this report have prefix `LogicUnity.Lanes.AstraC2`, except the explicitly attributed earlier theorem. The sources end with their axiom audits. The final theorem has only the three standard axioms listed above.

**EXECUTED.** A separate `lake env lean LogicUnity/Lanes/AstraC2/NoStrict.lean` re-elaborated the final source and printed the same three axioms. `lake env leanchecker` replayed the final module, then a second invocation with `--verbose` and all eleven module names replayed every new module successfully. The three generators reproduced `PrefixPaths.lean`, `RankPaths.lean`, and `NoStrict.lean` byte for byte. A word-boundary scan of all eleven new Lean files found zero occurrences of proof placeholders, new axiom declarations, unsafe declarations, or native decision procedures.

The Python runs used `source ~/.local/share/python-env/bin/activate` and `python3 -B`. The following reproduce the certificate data or generated modules. Commands generating Lean source print it to stdout.

```sh
python3 -B lanes/astra/C-residual/mixed_rank.py
python3 -B lanes/astra/C-residual/prefix_paths.py
python3 -B lanes/astra/C-residual/rank_paths.py
python3 -B lanes/astra/C-residual/moment_certificate.py
python3 -B lanes/astra/C-residual/moment_lean.py
```

**EXECUTED.** The following bounds identify the exploratory runs. Search failures below describe only the specified runs.

| Probe | Inputs | Result |
|---|---|---|
| Binary prefix separation, `prefix_geometry.py` | Prefixes 1–12, suffix codes 1–63, tuple sizes 4 and 3 | At most two of seven splits for four rows. Three splits for (1, 2, 5) before checking strict paths. |
| `ranked` in the same script | Endings t, f, unrestricted; maximum prefixes 25, 24, 13 respectively; suffix codes through 127 | An unrestricted three-row certificate for (1, 2, 4). The two restricted runs returned none. |
| `numeric_cuts` | (max prefix, max suffix code, levels) = (63, 127, 4) and (31, 63, 3) | The four-prefix certificate above and a three-prefix example. |
| `rank_probe.py` | (multiplier, offset, number of prefixes, max suffix code) = (3,1,80,255), (3,2,80,255), (2,1,80,255), (3,0,80,255), (3,1,125,1023) | The ternary-2 run supplied the three prefixes (5,8,20). The larger ternary-1 run also found a triple. Only the ternary-2 paths enter the proof. |
| `bit_balance`, `flip_probe.py`, and the binary-feature LP probe | Rectangle bound (127,127); flips (120,511) and (200,4095), also signed cycles at (200,4095); single suffix-pair feature tests through prefix 4095 and suffix code 31 | These attempts produced no certificate. Allowing the weighted comparisons to range over all equally long words gave the finite certificate above. |
| `moment_probe.py` | Degree 2, lengths 3 through 7; degree 3, lengths 6 through 10, stopping at the first candidate | The solver first returned candidate supports at lengths 6 and 8 respectively. Only the degree-three support was used and independently verified. |

LU-C-Q5′ has no surviving case. A next mathematical question is whether the mixed-prefix rank argument can force full ternary rank in dimension four. That would require a new rank certificate and a new analysis of the translation spectrum.
