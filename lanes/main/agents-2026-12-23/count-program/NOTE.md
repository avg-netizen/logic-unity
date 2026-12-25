# count-program: Π¹₂-CA₀ proves the program's order to be well-ordered, for each k

Lane C, 25 December 2026, Claude Opus 5.6. The count is [hand], read twice (`../read-count/NOTE.md`); the proof that is counted is in Lean (`RoadCoreTwoPlainCount`, 64 lines, official build passed; axioms propext, Classical.choice, Quot.sound). T is Π¹₂-CA₀. No safeguard stop; rows 33 and 35 to 38 not touched.

## 0. Result

> **For each single k, T proves that the computable order `CoreTwo.Rk k` is a well-order.** Beyond the count in `../count-two/NOTE.md` only ACA₀ is needed.

`Rk k` is the relation from the proof of `CoreTwo.Recursive`: the sums of the points of the program `prog k tl`, coded by numbers. So the order that is proved computable and the order that T proves to be a well-order are now the same one, given by the same index.

**No isomorphism is needed.** `iso_run` compares the program with lane B's structure C(C_k/∅). But lane B's proof that this structure is well-ordered has two parts: k steps build a well-ordered model S with a chain of k points; then C(C_k/∅) is mapped into S. The second part works for the program directly. So the program's points are mapped into S, and C(C_k/∅) does not occur.

This also makes the count shorter. T need not know that every possible step is carried out at some time, nor that relations reflect among the generated points, nor anything on lists in which each task returns.

## 1. The proof in Lean

- `Steps k s`: s begins with the chain of k points, and each stage is equal to the one before or a step from it.
- `cov_into`: if S satisfies the laws, its relations reflect, and it contains points g₀ < … < g_{k−1}, each ⊏₂ each later one, then there is an increasing map of all points of s into S.
- `steps_wf`: the points of s are well-ordered. (S is the model of `RoadFree.chains`.)
- `points_wf`: this for the program.

It uses `sq_of` (a step is an insertion of a template), `sq_val` and `sq_cov` (coverings extend). All of them are in `RoadCoreTwoPlainSeq` and `RoadCoreTwoPlainRef`.

## 2. The count

Fix k. D_n is `prog k tl n`, a number; E_n is its finite list of points. S = (E, <, R1, R2) is one set, with WO(S). "Arithmetical" means arithmetical in S.

| Step | Lean name | What is used | Verdict |
|---|---|---|---|
| The program | `prog`, `tl`, `prog_prim` | n ↦ D_n is primitive recursive; T has its recursion equations | RCA₀ |
| The order | `Fld`, `Rk`, `rkP` | `Rk k` is primitive recursive in the same way. T proves that its field consists of the codes of the sums over ⋃E_n, one code each, and that it is a linear order: the lexicographic one. | RCA₀ |
| Each D_{n+1} is D_n or an insertion that the rules allow | `prog_ok`, `put_step`, `step_nx`, `copy_ins`, `tp1` | finite combinatorics on D_n. "x <₁ l" is a decidable relation, but l runs over all lists over E_n, so the statement is Π⁰₁. It is shown for a D_n that satisfies the laws; with the next row this is one induction (`prog_ok`). | RCA₀ |
| Each stage satisfies the laws; what the earlier point sets satisfy | `sq_ok`, `mv_ok`, `nx_ok`, `hs_ins` | induction on n for a Π⁰₁ statement on D_n. The earlier point sets are finite lists in D_n. | RCA₀ |
| Later stages do not change the relations between old points | `sq_mono`, `sq_old` | induction on n, Π⁰₁ | RCA₀ |
| **S exists**: T proves that there is a well-ordered model with a chain of k points, each ⊏₂ each later one | `exists_chn`, `Chn.rea` | **the k steps of `../count-two/NOTE.md`, sections 3 and 4**, not counted again. That the laws hold in S and its relations reflect is the arithmetical part of "S is a model". | **T**, k uses of `Refl` |
| "f is a covering of stage n in S" | `Cov` | f is a finite map from E_n to E, a number. The condition on <₁ quantifies over all lists over E_n. | arithmetical formula |
| The start | `cov_into`, first part | the map i ↦ gᵢ is a covering of D₀, by betweenness in S | ACA₀ |
| One insertion, extension of a given covering | `mv_val`, `nx_val`, `ins_cov` | one instance of reflection in S for one template: for down₁ `Ref1`, for down₂ `Ref2`, for up₂ `Up`. These are arithmetical statements that hold in S. For up₂ the hypothesis "copies cofinally below f(a)" comes from the induction hypothesis of the next row, for one finite set H at a time; no set is formed. The new values are finitely many. | ACA₀ |
| **Every covering of stage m extends to stage n, with the points that were put below a above a given finite set** | `sq_val` | induction on n for: *for all m ≤ n, all f, all a, all finite H there is f′ …*. All quantifiers run over numbers. So this is arithmetical induction. | ACA₀ |
| The map on all points | `sq_cov` | The relation "f′ is a covering of stage n+1 that extends f" between numbers is a set, by arithmetical comprehension. `choose! nxt`: the least such f′. Then f₀, f₁, … by primitive recursion in this set. That fₙ is a covering of stage n and that they extend each other: arithmetical induction. f(x) = fₙ(x) for the least n with x in E_n (`Nat.find`). | ACA₀ |
| No descending sequence of points | `steps_wf` | its image under f would descend in E | ACA₀, WO(S) |
| No descending sequence of sums | `Pt.map`, `map_lt_on` | l ↦ f(l), term by term, is increasing from the sums over ⋃E_n to the sums over E. These are well-ordered by (a) of `../count-two/NOTE.md`, section 3. The same with one more point on top. | ACA₀, WO(S) |

**All inductions:** Π⁰₁ (laws, old points) and arithmetical (`sq_val`, the sequence fₙ). **All recursions:** the program; the sequence fₙ, with numbers as values. **All choices:** least numbers. No set quantifier occurs in any formula above, except in WO(S).

## 3. The ordinal

`Rk k` is given by an index of a linear order, and T proves by section 2 that this index has no descending sequence, also with one more point on top. So **its type is < |T|** (definition of |T| as in `../count-two/NOTE.md`, section 5). By `CoreTwo.Recursive` and `TypeIsSup` [Lean], outside T, the type of the core of R₂⁺ is the supremum of these types. So it is ≤ |T|.

T proves nothing here on the core, nor that the orders for all k at once are well-ordered. The proofs in T form a computable sequence, one for each k.

What the bound Core(R₂⁺) ≤ |Π¹₂-CA₀| now rests on outside Lean:

1. the count of the k steps (`../count-two/NOTE.md`, sections 1 to 3);
2. the theorem that every set lies in a coded β₂-model (section 4 there, by citation, with a proof from Kondo's theorem);
3. the count above.

The point "that the theory sees the isomorphism" in `../core-two-plain/NOTE.md`, section 4, is no longer needed.

## 4. Files

`lean/LogicUnity/CrossRepo/RoadCoreTwoPlainCount.lean`. `texts.py`: page texts, not applied (`--show`, `--apply`; `LOGTEXT` is the log paragraph). `scratch/Ax.lean`: prints the axioms.
