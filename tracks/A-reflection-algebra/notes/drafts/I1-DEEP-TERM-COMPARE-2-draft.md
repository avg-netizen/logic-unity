# I-1 component 6 (draft 2): finitary Veblen notation to the small Veblen ordinal, and the marker-body fragment

2026-12-14 · Claude subagent, component 6 lane (comparison), continuing A-R995 ·
Candidate A only. Grades: PROVED (kernel-checked here), EXECUTED (`#eval` output), CONJECTURE.

## Files

All six files are new. No existing file was edited, and none of them is in `Imports.lean` yet.

| File | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/FiniteArityVeblen.lean` | 487 | semantic layer over AstraA6 `finiteVeblen` |
| `lean/LogicUnity/CrossRepo/FiniteArityVeblenCode.lean` | 859 | the computable notation, its comparison, and the correctness proofs |
| `lean/LogicUnity/CrossRepo/FiniteArityVeblenArith.lean` | 445 | `plus`, `power`, `pred1`, `phiAt`, `iotaAt` |
| `lean/LogicUnity/CrossRepo/FiniteArityVeblenExample.lean` | 72 | executable checks |
| `lean/LogicUnity/CrossRepo/DeepTermCompare2.lean` | 402 | the marker-body fragment of DeepItems |
| `lean/LogicUnity/CrossRepo/DeepTermCompare2Example.lean` | 43 | executable checks |

**Check.** `lake build LogicUnity.CrossRepo.DeepTermCompare2Example LogicUnity.CrossRepo.FiniteArityVeblenExample` completes (3,366 jobs).

* None of the four main files produces an error or a warning.
* No `sorry`, `admit` or `native_decide` appears in them.
* Every `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
* The concrete examples are proved with `simp`; none uses `decide` or `native_decide`.

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| 1 | Finitary Veblen function `V f [a_k,…,a_1] x`, defined over AstraA6 `finiteVeblen`. Fixed-point lemma (`fixed_point`). Head comparison: (S1) `lt_of_lexLt`, (S3) `lt_of_lexGt` with the exact equality test `E`. Injectivity on normal forms (`eq_iff_of_nf`). `smallVeblenOrdinal = ⨆ svoStep d` and closure `V_lt_svo` | PROVED |
| 2 | A computable notation `Code`: `zero`, `node e n r = ω^e·n+r`, and `atom [a_k..a_1] x = φ(a_k..a_1,x)`. `less_spec`: `less` is `<` on values. `eq_spec`: syntax is unique on normal forms. `valid_iff`: `valid` decides `Good`. `cmp_spec`. `eval_lt_svo`: every normal form is below S | PROVED |
| 3 | Arithmetic on the notation, each with a value theorem: `plus`, `power`, `pred1`, `phiAt o b` (`= φ_o(b)`, normalized), and `iotaAt o x` (least β with `x < φ_o(β)`) | PROVED |
| 4 | DeepItems fragment `InF2` ⊋ `InF`: adds markers `mark nil b` with node-only bodies, followed by any number of nodes, under any unit. `nfp_spec`: the normal form gives the value and the forest operator. `cmp2_spec`, `cmp2_rank` (exact ranks of `t.rows`), `inF_sub`, `val_lt_svo` | PROVED |
| 5 | Unit values in `InF2` include φ(ω^v, ·) for every body value v ≥ 1, so the fragment passes φ(ω,0). Checked: φ(ω,0), φ(ω^ω,0), φ(ω^ω^ω,0), φ(ω,ω), φ(ω,1) | EXECUTED (codes), PROVED (by `nfp_spec`) |
| 6 | The supremum of `InF2` values is Γ₀ | CONJECTURE |
| 7 | Markers after a nonempty forest (`mark l b`, `l ≠ nil`), the threshold case | not done; CONJECTURE (§4) |
| 8 | Goal 3: copy-head stems to S, the notation map on the S-stage call tree, and the Lean side of RCA₀ ⊢ Ranked(SVO stage) ↔ WO(ϑΩ^ω) | not reached (§5) |

## 1. Semantic layer (`FiniteArityVeblen`)

`V f l x` is defined by list recursion: `V f (a :: l) = V (Sec |l| f a) l`, where `Sec m f a = finiteVeblen m f (leadingCoordinates m a)`. All facts are imported from AstraA6:

* normality: `finiteVeblen_eq_rangeHierarchy`, `rangeHierarchy_stages`;
* fixed-point membership: `mem_range_finiteVeblen_leading`, `finiteVeblen_block`.

**Fixed-point lemma (PROVED, `fixed_point`).** Suppose the lists `cs` and `ds` first differ at a position where `cs` is smaller, and every later coordinate of `cs` is below `z`. Then for `z` a value of `V f ds`, `V f cs z = z`.

**Comparison at a head difference.** Both lemmas hold without any normal-form hypothesis.

* (S1) If `a < b`: `V(a::P) y < V(b::Q) x` iff every element of `P`, and `y`, is below the right value.
* (S3) If `b < a`, with `c` the left value:

  `c < V(b::Q) x` iff `(∃ d ∈ Q, c < d) ∨ c < x ∨ ((∃ d ∈ Q, d = c) ∨ x = c) ∧ ¬E c Q x`.

  Here `E c R y` is the exact test for `V g R y = c` when `c` is a fixed point of the diagonal (`E_spec`): the first coordinate of `R` equal to `c` must be followed only by zeros, and the argument must be 0; or, if no coordinate equals `c`, then `y = c`.

The equality test is what makes comparison decidable when the right term is not in normal form. The NF check `c < φ(L;x)`, for each component `c`, needs exactly this.

**Small Veblen ordinal.** `svo_eq_iSup` restates AstraA6's `smallVeblenOrdinal` as `⨆ svoStep d`, and `V_lt_svo` shows it is closed under `V (ω^·)`.

## 2. The notation (`FiniteArityVeblenCode`)

Atoms carry a nonempty coordinate list with a nonzero head, so different arities are compared through padding. `Good` requires every coordinate and the argument to lie strictly below the value. `Code` has a hand-written `DecidableEq`, because the inductive type is nested.

`less` on atoms works in three steps:

1. Pad the shorter list with leading zeros.
2. Find the first syntactic difference (`firstDiff`, `cut`).
3. Apply (S1) or (S3); `efun` implements `E`.

Mixed atom/node cases go through the hereditary Cantor arithmetic `EpsTerm` (Dec8), as in `EffectiveFiniteVeblen`.

The main theorem `main` has two parts:

* `less a b ↔ a < b` when `a` is `Good` and `b` is only `Pre`, meaning its components are normal but the atom itself may not be;
* `eval a = eval b ↔ a = b` for `Good` `a` and `b`.

The relaxed right-hand side is what lets `valid` call `less c (atom L x)` before the atom is known to be normal.

EXECUTED (`FiniteArityVeblenExample`):

* the chain ε₀ < φ(ω,0) < Γ₀ < Γ₁ < φ(1,1,0) < φ(2,0,0) < Ackermann < φ(ω,0,0,0,0);
* non-normal forms rejected: φ(Γ₀,0), φ(1,φ(2,0,0),0), φ(1,0,φ(2,0,0)), φ(1,Γ₀), φ(1,0,0,φ(1,0,1,0)), and a zero head;
* φ(1,0,0,Ack) accepted;
* φ(Γ₀,1) < Γ₁.

PROVED there with `simp`, no `decide`: `eval Γ₀ < eval Ack` and `eval φ(ω,0,0,0,0) < S`.

## 3. The marker-body fragment (`DeepTermCompare2`)

For a body `b` with value `v`, the marker `mark nil b` has operator `it Delta (ω^v) (action 0) = MH (action 0) (ω^v)`. Every forest in `InF2` has one of three operators:

* `Hier (action 0) c`, for node-only forests;
* `Hier (Delta (action 0)) c`, for an empty body followed by nodes;
* `Hier (MH (action 0) (ω^v)) c` with `v ≥ 1`.

For each, a "least operator" `g` exists at some Veblen level `o`, meaning `g t` is the least common fixed point of the φ_j (j < o) above `t`:

* `o = 1`: `least_one`, from `calibrates 0`;
* `o = 2`: `least_two`, from `Relative.relative_main` with `i = 1`;
* `o = ω^v`: `least_pow`, from `relative_main` at a limit `i`.

`least_form` (from `TrackA.closed_form`) then gives two equations:

* `g x = φ_o(ι_o x)`;
* `Hier g c x = φ_o(ι_o x + ω^c)` for `c ≥ 1`.

`stepAt`, `hA` and `FOp.apply` compute these. `nfp` carries a value and a symbolic operator `FOp` for each term, and `nfp_spec` proves both by induction over all zones. Bodies also have the stem `Delta`, which is part of the same statement.

EXECUTED (`DeepTermCompare2Example`):

| Term | Value |
|---|---|
| `unit nil (mark nil nil)` | ε₀ |
| `unit nil (mark nil (node nil nil))` | φ(ω,0) |
| `unit nil (mark nil bω)` | φ(ω^ω,0) |
| `unit nil (mark nil bωω)` | φ(ω^ω^ω,0) |
| one extra node | φ(ω,ω) |
| nested unit | φ(ω,1) |

The comparisons come out as expected. `cmp2?` returns `none` for `mark (node nil nil) nil`.

## 4. Thresholds: markers after a nonempty forest (not done)

**`mark l b` with `l ≠ nil`.** The operator is `MH (Hier (action 0) c) (ω^v)`. The base `Hier (action 0) c` is calibrated only above `c`, so no least operator is available from the existing lemmas. A proof would need a "least above τ" variant of `closed_form` and `relative_main`. CONJECTURE: for `v ≥ 1` the unit value is the least φ_{ω^v}-value above `max(x, c)`. The successor (`v = 0`) and nested cases are more delicate.

**Gemini memo (2026-12-14, relayed by the main thread; treated as unchecked input).** The memo says the 3-tuple state (level, τ, c) of the first draft's §4 is wrong at c = 0, a ≥ 2. Its counterexample:

* `mark(mark(node(nil,nil),nil),nil)` and `mark(node(mark(nil,nil),nil),nil)` both get the state (2,1,0);
* their values at 0 differ: ζ₀ against φ₂(ω).

The memo proposes a 4-tuple (a, τ_prev, c_prev, c) with Delta ↦ (a+1, max(τ_prev, c_prev), c, 0).

Both example forests have a marker after a nonempty forest, so both lie outside `InF2`, and nothing proved here relies on the 3-tuple. Two consistency checks:

* The `InF2` pieces of the memo's examples agree with its values. `node (mark nil nil) nil` has operator `Hier (Delta (action 0)) 1`, and at 0 that is `least_two`'s φ₂(0) = ζ₀.
* `stepAt`'s "unfold once at c = 0" matches the memo's remark that one unfolding suffices. It is PROVED here only for the three unthresholded operators.

The memo's dilator claim (every forest/item operator, OM included, is a dilator in x) is not examined here.

## 5. Goal 3: not reached; what is now in place

The S stage enters DeepItems through `.omega` (value S) and through copy heads (`copy`, `deepStem`, `B d`). Neither is in `InF2`.

What exists now:

* a computable notation of type ≥ S. Every normal form is below S. That its order type is exactly S, i.e. that every ordinal below S has a code, is not proved: CONJECTURE, the standard Veblen normal form theorem.
* closed forms for every marker-with-empty-prefix operator.

Still missing:

* (a) closed forms for `copy b k` stems: `deepStem` at depth `d`, which should be the finite-arity levels φ(1,0,…,0) of `P_eq_finiteVeblen`;
* (b) the threshold case (§4);
* (c) a notation map on the call tree of `Floor.bare 2`, with cofinality along `TransGen rawStep` as in `DeepTermCompareCofinal`.

With (a)–(c), `acc_notation_of_acc_calls` / `acc_code_of_acc_rows` transfer verbatim, using `FiniteArityVeblenCode.less` as the executable order.

H (RCA₀ ⊢ Ranked(SVO stage) ↔ WO(ϑΩ^ω)) stays a CONJECTURE.

One gap matters for the RCA₀ reading: `less` is proved correct only through ordinal values. A proof that `less` is a linear order, done on syntax alone, is not formalized.

## 6. Effect on I1-PROGRAMME

**Component 6.**

* The repo now has a computable finitary-Veblen notation up to S, with comparison proved against Mathlib ordinals. Before this, `Code` stopped at φ(ω,0).
* The DeepItems comparator covers markers with node-only bodies (values reach φ(ω^v,·)), and the exact ranks of the corresponding literal patterns.

**Component 8.** No new lower bound. The Acc transfer for `InF2` (cofinality of marker terms along raw steps) is not done.

**No overlap with other lanes.** DeepRequests, Higman/Kruskal, reflection certificates and the strip comparison are untouched.
