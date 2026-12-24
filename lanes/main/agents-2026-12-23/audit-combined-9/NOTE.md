# audit-combined-9: second reader for `Mif*`, `Res*`, `Rco*` and `RstMore`

24 December 2026, Claude (Opus 5.6), subagent. Read: (a) `RoadWeakBaseMif{List,Fun,Sen}`, the definitions, statements and formulas, and the proofs of `min_pick`, `min_list`, `idx_fun`, `om_list`, `lisF_iff`; (b) `RoadWeakBaseRes*`, the definitions, statements and formulas; (c) `RoadWeakBaseRco{Rev,Form,Tree,Cov}`, `RoadWeakBaseRstMore`, definitions, statements and the proofs of `RcoTree`, `RcoCov`, `RstMore`. In addition the statements of `RoadWeakBaseRea*`, which came while I was reading.

**No error** in a definition, a formula or a statement. One wrong sentence on the page `weak-base/EXPOSITION.md`, which was mine (point 1).

## Errors and missing things

1. **My sentence "whether one recognized tape covers another depends only on their rows" says nothing**: a tape is its rows, and `Cov` is a relation between tapes by definition. The content is `tree_rows`: two legal sources with the same rows have the same tree, so it does not matter which source the parser finds. Corrected on the page. The heads of the modules say it rightly.
2. **I am not independent.** The author of `Rco*` used definitions below them that I had a part in (sources, trees, printing, covering); all sessions are of one model.
3. (a) `LisD D' L D s` does not say that s is a coded sequence (`IsSeq`), nor that its entries are different. `min_list` and `listX` say the first and bound the length; `om_list`, `LisF`, `lisFX` do not. Nothing is lost: any number has a length and entries, and the entries are exactly the minimal copies.
4. (a) The bound b in `Bnd n b` is not unique, and there is no function n ↦ b in the statement. "At most b(n)" on the page means: for each n there is a b that serves all patterns with n places and all well-orders. `listX` says this.
5. (a) `InfO` ("infinite" = an increasing m-tuple for every m): N:min-finite says that the link with an unbounded domain is not stated. It holds [Lean, `inf_iff`, below].
6. (b) The hypothesis `Inv` speaks about all linear orders, the theorem on paper about well-orders. No loss [Lean, `prop_wo`, below].
7. (b) As the note says: only properties whose types form a set of the model, and no theorem that `ResB` on ℕ is `closed_parts`. I compared the two by reading: `closed_parts` has a finite set of pairs (closed pattern, places) and the least copy of the whole pattern; `ResB` has a finite list of types (datum of the hull, places) and the least tuple of points of a type. They agree because the hull of the least tuple of a type is the least copy of its datum; this step is by hand.
8. (c) `cov_tre`, `tcov_clash`, `tcov_good` ask that the tapes are coded lists (`Ls`). For printed tapes this holds (`ls_stm`, `fr_RR`). `Tre` is defined through "there is a legal source"; the clauses `tre_fac`, `tre_rai`, `tre_mov` are theorems in one direction, not a definition from the rows. The note says so.
9. Not read: proofs in `ResDic`, `ResLow`, `ResUp`, `ResMul*`, `Rea*`, `MifStd`, `RcoForm`; and `PROOF.md` of `rows-cover` with the relation ⊑.

## (a) Lists of minimal copies

| Item | Verdict |
|---|---|
| `LisD` | the entries of s are exactly the minimal copies of D; point 3 |
| `LisI` | pairs (E, s′); d is minimal iff d is the part at s′ of the least copy of one of the E. Pairs whose E does not occur count for nothing, right |
| `InfO`, `LisF`, `Bnd` | as described; F may depend on the well-order and serves all D with n > 0 places |
| `min_list` | good order, n > 0; at most b entries |
| `om_list`, `idx_fun`, `lisF_iff`, `good_iff_min` | right. In `idx_fun` J stands before the order, so it is one function for all |
| `listX`, `goodMinX`, `omLX`, `idxX`, `lisFX` | indices read one by one, right; the right sides of the `tru_…` are the statements of the theorems |

The place where BΣ⁰₂ could slip in, collecting the least copies of all small patterns, is `bounding` applied to `W`, and `W` is bounded (`ren_lea`); right.

## (b) The restriction theorem

| Item | Verdict |
|---|---|
| `Pts`, `Hull`, `Plc`, `Typ` | m names in any order, repetitions allowed; least closed superset; places; type = (datum of the hull, places) |
| `Abv`, `TypIn`, `MinP`, `Lea` | place by place ≤; type in Θ; minimal; least tuple of a type |
| `ResB` | Θ is a set of the model; T is chosen before the world; the minimal tuples are exactly the least tuples of the types in T, and each tuple of the property is above one. Numbers in Θ that are no types do no harm |
| `Inv`, `prop_iff`, `typIn_inv` | right; point 6 |
| B = 0 | then β + ξ is the identity, the facts on S are trivial and equal in all worlds, and `ClosedB` asks nothing more; so this is the level without a named map |
| `FD`, `FL`, `Sf`, `ShR` | ω + Y; finite exponents go up by one, those of Y stay: ω·ω^e = ω^(1+e); right |
| `ClosedM`, `FctS`, `DatM`, `HullM`, `TypM`, `ResM` | preimages under ω·ξ belong to closed tuples; the two kinds of facts are the ones of `rep S`: y_q = ω·y_p, and y_q is a value |
| `resX`, `owoX`, `resMX`, and `reaX`, `reaMX`, `owqX` | indices read one by one, right. `owoX`: names over the numbers, so ω^ω. `owqX`: pairs with the first place first, so ω² and ω^(ω²). In `reaX` m is a variable, in `resX` a numeral |
| `res_iff`, `resM_iff`, `rea_iff`, `reaM_iff` | right as described; m standard and not 0 in the first two |

**What a type is, in plain words** [Lean, `typ_plain`, `typM_plain`]: two tuples of points have the same type iff they come from one tuple of names over the numbers by putting two increasing lists of exponents in place of 0, …, r − 1. For ω·ξ the finite exponents stay as they are, only those of Y are replaced. So the closed sets are not needed to say what the theorem is about.

## (c) Trees of tapes, covering, descent

| Item | Verdict |
|---|---|
| `ts` | the tree of a source, where raises in front of a seed are left out; right, since they are not seen in the rows |
| `Tre`, `tre_fun`, `tree_rows` | right; any level k |
| `TCov`, `cov_tre`, `cov_rows` | right, with `Ls`. No parser occurs in `TCov` |
| `tcov_clash`, `tcov_good` | `cov_clash`, `cov_good` for `TCov`; good pairs on the coded lists that are recognized |
| `rcdSent`, `asc_code`, `rcdSent_not` | the descent part of `codSent` with the order reversed; `tru_rcdSent` says it; refuted by the tapes print(asc n) |
| `no_descent_of_good`, `good_cod`, `cod_seed` | right; the first needs no KT(Σ) |

[Lean, `cov_print`]: for legal p, q: print(p) is covered by print(q) iff the tree of can(p) embeds in that of can(q). No parser on either side.

## Checks

`scratch/Ctl.lean` (`inf_iff`, `typ_plain`, `typM_plain`, `prop_wo`) and `scratch/Ctl2.lean` (`cov_print`): exit 0, only propext, Classical.choice, Quot.sound.

## Suggested texts

**ROADMAP.md**, old (once):
> [Lean, not audited, N:restriction-models]

new:
> [Lean, second reader N:audit-combined-9, N:restriction-models]

**ROADMAP.md**, old (once):
> [Lean, not audited, N:restriction-all]

new:
> [Lean, statements: second reader N:audit-combined-9, N:restriction-all]

**ROADMAP.md**, old (once):
> covering of recognized tapes depends only on the rows [Lean, not audited, N:rows-cover]

new:
> legal sources with the same rows have the same tree (`tree_rows`), so covering does not depend on the source that the parser finds [Lean, second reader N:audit-combined-9, N:rows-cover]

**ROADMAP.md**, old (once):
> [Lean, no second reader, N:min-finite]

new:
> [Lean, second reader N:audit-combined-9, N:min-finite]

**ROADMAP.md**, old (once):
> (`no_descent_of_good`) [Lean, not audited, N:finite-rest, N:audit-method]

new:
> (`no_descent_of_good`) [Lean, second reader N:audit-combined-9, N:finite-rest, N:audit-method]

**ROADMAP-DETAILS.md**, old (once):
> [Lean, `RoadWeakBaseRes*`, not audited, 

new:
> [Lean, `RoadWeakBaseRes*`, second reader `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`, 

**ROADMAP-DETAILS.md**, old (once):
> [Lean, `RoadWeakBaseRea*`, not audited, 

new:
> [Lean, `RoadWeakBaseRea*`, statements: second reader `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`, 

**ROADMAP-DETAILS.md**, old (once):
> is not empty there (`cod_seed`) [Lean, not audited]

new:
> is not empty there (`cod_seed`) [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`]

**ROADMAP-DETAILS.md**, old (once):
> [Lean, `RoadWeakBaseMif*`, `lanes/main/agents-2026-12-23/min-finite/NOTE.md`, no second reader]

new:
> [Lean, `RoadWeakBaseMif*`, `lanes/main/agents-2026-12-23/min-finite/NOTE.md`, second reader `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`; `MifStd` not read]
