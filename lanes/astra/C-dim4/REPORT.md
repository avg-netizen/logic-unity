# Track C · Dimension four

**PROVED · 15:29 CST, December 10, 2026.** The unrestricted dimension-four question is equivalent to its restriction to the explicit family below. Seven original rank signatures survive. With exact leading radix equations there is one signature and a rank-two condition on two specified products. The existence of a strict rule in the family remains open. All theorem names below have prefix `LogicUnity.Lanes.AstraC3` unless another namespace is given. In each strictness statement, the interpretation has dimension four, weakly orients all eleven rules, and satisfies `∀ s, 1 ≤ I.mat s 0 0`. A strict rule means a strict inequality of the top-right affine entry for that rule.

Write **F,T,A,B,C** for the original four-by-four leading matrices of binary zero, binary one, ternary zero, ternary one, ternary two. A rank signature lists them in that order. Compression retains the diagonal blocks on the strongly connected components of the union of digit supports. Compression preserves characteristic polynomials and determinants. It can lower rank. All five ranks in the lists below are original ranks.

## Proved reductions

**PROVED.** `dim4_no_strict_iff_residual` in `Result.lean` gives the equivalence
`NoStrict 4 ↔ ∀ I, first-diagonal bounds → weak orientation → remainingFamily I → ∀ r, ¬ I.StrictlyOrients r`.
The nontrivial direction uses `strict_dim4_residual`, which proves that every strict interpretation belongs to `remainingFamily`. The table and the conditions below specify that family. [Lean statements and proof](../../../lean/LogicUnity/Lanes/AstraC3/Result.lean)

| Original binary ranks (F,T) | Possible original ternary ranks (A,B,C) |
|---|---|
| 4,4 | 3,3,3 |
| 4,3 | 4,3,3 or 3,3,3 |
| 3,4 | 3,3,4 or 3,3,3 |
| 3,3 | 4,3,3 or 3,3,3 |

1. The original rank signature is one of these seven (`strict_seven_signatures`). In particular, B is singular in every surviving case. Membership is a necessary condition for a strict solution. Existence in each row remains open.
2. The **original** square F² and the **compressed** F both have rank at least three (`strict_square_f_rank`, `strict_compressed_f_rank`).
3. If A or C is invertible, the two compressed binary ranks differ (`no_strict_of_endpoint_equal_ranks`).
4. Let `ExactLeading I` mean that the original leading matrices satisfy FA=AF, FB=AT, FC=BF, TA=BT, TB=CF, TC=CT. Under this hypothesis the only surviving signature is **33333**, and **rank(FC)=2 or rank(TA)=2** (`strict_exact_rank_two`). A strongly connected digit support implies `ExactLeading I` by the returning-pair equations. The affine columns still have the original weak inequalities. Thus each of the other six signatures requires a reducible digit support and a failure of at least one original leading equation.

The theorem addresses all eleven rules, including the five boundary rules. In addition to the defining conditions, `no_strict_of_mixed_ranks` excludes any interpretation for which the compressed F,T,B,FC,TA all have rank three and one of compressed FB,TB has rank three. The existing `LogicUnity.TrackC.dim4_no_isolated_col` and `dim4_no_isolated_row` continue to apply to each row of the table.

**Why the square removes a signature.** A rank-three F with rank(F²)≥3 has equal kernels in powers one, two, and four. Its zero eigenvalue has algebraic multiplicity one. Characteristic-polynomial preservation then gives rank at least three for compressed F (`rank_ge_three_of_square`). If C is invertible, the reversed endpoint filtration puts im(compressed F) inside im(compressed T). When T is singular, the two ranks must both equal three, contradicting the endpoint theorem. This removes 33334. In the exact 33333 case, if FC and TA both have rank three, FC=BF gives im F=im B and hence rank(FB)=rank(F²)=3. The mixed-product theorem rules this out. Rank-nullity gives the lower bound two for every product of two rank-three blocks (`product_rank_two`).

## Proof route

1. **The fifth roots and the component lift (PROVED).** For invertible X with XF=FX² the identity tr(FXᵏ)=tr(F) holds for all natural k, in every finite dimension (`weighted_power_trace`). Hence every polynomial annihilating X vanishes at one when tr(F)≠0. In particular the primitive fifth-root quartic is impossible. In dimension four with F,A invertible and XA=AX³, the first four ordinary power traces coincide and det X=1. Ordinary and F-weighted Cayley–Hamilton give tr X=4, followed by the coefficients 6 and −4 and finally (X−I)⁴=0 (`translation_unipotent`). Positivity at the first state supplies the required nonzero trace on compression. On the compressed regular part four factors of the form Fᵃ(T−F) vanish. On original blocks a nonzero contribution from a four-factor group must cross a component strictly. Four successive crossings require five states. The resulting sixteen-factor bound shortens to four by the filtration of common kernels (`lift_four_differences`, `four_of_sixteen`). A fifth difference kills the homogeneous five-by-five matrix, hence the marked word value has binary degree at most four. `no_strict_of_regular` invokes the main session's `LogicUnity.TrackC.Moments4.no_strict_of_bitDegree4`. Its 386 weighted derivations use ten variable bits after the initial one.
2. **Individual ranks and endpoints (PROVED).** For each digit, three selected prefix rows share the digit as a right factor. Nine replayed derivations give three suffix-column differences, each isolating one row by sign. The positive first column rules out a dependence with coefficients of one sign. For three rows the remaining sign partition isolates a singleton, contradicting its comparison. This proves rank at least three with 45 paths in `RankF/T/A/B/C.lean`, assembled by `Rank.lean`. With A invertible, the descending subspaces Uⱼ=im(Fʲ) are invariant under all digits, and T sends Uⱼ into Uⱼ₊₁. On a stable subspace F is invertible. A second regular ternary digit makes the restricted system regular. Extending on a complement and choosing its binary scalar lets the trace argument apply there. Digit reversal and `swap_four` cover the opposite endpoint. This proves `endpoint_four` and `no_strict_of_two_ternary`.
3. **Removing regular B (PROVED).** For each digit component, retain its block and put the identity on its complement. The rank of each such padded matrix bounds its original rank from above (`rank_localBlock`). This bound is stronger than the rank bound for simultaneous block-diagonal compression. These padded digits satisfy the six exact equations and have positive binary trace. In the difficult case B is invertible and F,T,A,C have rank three. The equations imply im F=im A and im T=im C. From FT B=B F² one obtains stability of im F. The kernel of F is invariant and the quotient is regular in the needed digits. `quotient_four` and `middle_four` give local four-difference vanishing. The other cases use the spectrum and endpoint arguments. `four_of_local` assembles them and `no_strict_of_regular_middle` applies the quartic moment certificate.
4. **Padded moments for an invertible binary digit (PROVED).** When the original radix equations are exact, use the ternary image filtration. After h strict drops its stable subspace has dimension at most 4−h. Four drops would make a four-trit product zero, contradicting its first diagonal entry. On the relevant regular image the marked value of a fixed-length binary prefix p, a pad of h trits c, and a binary suffix s has the form b(p,c) + Σⱼ aⱼ(c,s) binom(value(p),j), with j≤3−h. The arbitrary offset b permits the original affine columns. `model_of_stable` proves this decomposition. `no_strict_of_pad` combines exact integer cancellations of all offsets and coefficients with a replayed all-rule path. When just one binary digit is invertible, either the ternary image supplies a regular restriction or the aligned endpoint case supplies a regular middle-trit image. The latter only needs the single pad c=1. `OneBinary.lean` handles both orientations.

| Padded certificate | Prefix bits | Pad length | Degree | Weighted segments | Rewrite steps |
|---|---:|---:|---:|---:|---:|
| `PadOne` | 3 | 1 | 2 | 51 | 656 |
| `PadTwo` | 2 | 2 | 1 | 131 | 1,265 |
| `PadThree` | 3 | 3 | 0 | 24 | 417 |
| `PadCenter`, fixed middle trit | 4 | 1 | 2 | 39 | 774 |

## Obstructions and falsifiers

**REFUTED (exact integer calculation).** Even in the all-rank-three family, the weak inequalities, exact leading equations, and rank-stable F² do not force (T−F)⁴=0. Take diagonal five-by-five homogeneous matrices whose diagonals are as follows.

| Symbol | Diagonal |
|---|---|
| f | (1,1,1,0,1) |
| t | (1,1,2,0,1) |
| Each ternary digit | (1,1,0,1,1) |
| Either marker | (1,0,0,0,1) |

All eleven rule products are equal. The ranks of F², FC, TA are 3,2,2, and (T−F)⁴ has leading diagonal (0,0,1,0). The marked potential is constant. Thus the matrix degree bound can fail on a state invisible to that potential. `diagonal_obstruction.py` verified every entry using integer diagonal products. This example satisfies the weak hypotheses and has no strict rule.

The same script verifies a second choice of markers with a positive edge from state 0 to every intermediate state and a positive edge back. Take the leading L block to have ones in its first column, the leading R block to have ones in its first row, all their other leading entries zero, L’s affine column zero and R’s affine column (1,0,0,0). All eleven rule products are equal even with these markers. The marked potential is one on all marked digit words. This version escapes the isolated-row and isolated-column tests.

**EXECUTED.** The four-row full-rank search did not produce the necessary cuts for every sign partition. The three-row certificates avoid the missing two-against-two comparison. `rank_scan.cpp`, `plane_probe.py`, and `line_orders.py` preserve these bounded searches. A satisfiable ordering in these relaxations gives no real matrix realization. For F², by contrast, 145 observed patterns at the 16,384 bound supplied a five-row contradiction with five non-betweenness constraints. The marked numeric prefixes are 4,8,12,16,20. If the common right factor has rank at most two, normalize each row by its positive first entry. The five rows lie on an affine line. The observed constraints put row 0 strictly outside each of (1,3), (2,3), (2,4), put row 1 outside (0,4), and put row 4 outside (0,1). No line order permits all five. The fifteen underlying paths contain 2,418 rewrite steps. The analogous T² search at bounds 16,384 and 32,768 gave satisfiable order relaxations. At the larger bound it had 52 patterns and 48 strictly separated pairs.

**EXECUTED.** The pure ternary seven-trit degree-four LP had 1,886 first-return edges and 938 nonconstant moments. HiGHS reported infeasibility. Several eight-trit and tail-augmented variants were infeasible or timed out. These runs leave other families of ternary certificates open. In the padded searches, each positive LP support was tested in exact integer arithmetic before use. One 542-element numerical support had exact nullity zero after thresholding and was discarded (`padded-small.log`).

**CONJECTURE.** No interpretation in the surviving family strictly orients a rule. A real interpretation with the stated nonnegative matrices, normalization, eleven entrywise weak inequalities and one positive marked gap falsifies it. The initial idea that strictness might imply invertible B amounts to the whole remaining problem now that `no_strict_of_regular_middle` is proved. No full-rank certificate was found for that implication.

**Next mathematical test.** On exact rank-three digits, study the subspace generated by columns of marked suffix differences and the rows obtained from marked prefixes. The diagonal example explains why a successful vanishing lemma should target their pairing. A falsifier for the proposed scalar degree bound is a weak exact-leading interpretation in the surviving family and a binary word with a nonzero scalar fifth Boolean finite difference for its marked value. For reducible supports with a regular binary digit, determine whether component crossings still allow the padded moment model, or give an exact weak interpretation whose marked values violate that model. Leading equalities can be strict across components and the affine offset alone does not account for those crossings.

## Reproduction and verification

All 39 Lean modules built and occur in the import closure of `Result`. The named aggregate build was repeated successfully; see `reproduction-build.log`. A separate process re-elaborated `Result.lean`, a client imported the equivalence, and `leanchecker --verbose LogicUnity.Lanes.AstraC3.Result` independently replayed the final module with exit code zero. The corresponding logs are `reelaborate-result.log`, `import-result.log`, and `kernel-final.log`. The aggregate target printed only `propext`, `Classical.choice`, and `Quot.sound` for the joint reduction and its component theorems. See `final-build.log`. The final source audit checked all 39 modules for proof placeholders, new axioms, native decision procedures, unsafe declarations, and a closing `#print axioms`; see `source-audit.log`.

Reproduce the aggregate target from the repository root with

```sh
cd lean && lake build LogicUnity.Lanes.AstraC3.Result
```

All Lean modules are under `lean/LogicUnity/Lanes/AstraC3/`. The exact path generators `rank_paths.py`, `square_paths.py` and `write_pad.py` live beside this report. Run Python from the repository root with `source ~/.local/share/python-env/bin/activate`. All ten generated sources reproduced byte for byte, comprising the five individual rank modules, the square certificate, and the four padded certificates. `padded_flow.py` uses HiGHS to nominate supports, and integer nullspaces and direct integer balance checks to certify them. The Lean replay uses ordinary kernel reduction. The rank and spectral proofs use only `propext`, `Classical.choice`, and `Quot.sound`.

Two optional multi-module `leanchecker` runs reached their bounds, 430 seconds for 34 individually named modules and 80 seconds for the full namespace. The targeted builds covered all 39 modules. The additional checker replay of the final equivalence module succeeded.


The following commands repeat the integer witness and regenerate representative certificates without modifying the Lean sources.

```sh
source ~/.local/share/python-env/bin/activate
python3 -B lanes/astra/C-dim4/diagonal_obstruction.py
python3 -B lanes/astra/C-dim4/square_paths.py | cmp - lean/LogicUnity/Lanes/AstraC3/SquareF.lean
python3 -B lanes/astra/C-dim4/write_pad.py 4 1 3 2 1 | cmp - lean/LogicUnity/Lanes/AstraC3/PadCenter.lean
```
