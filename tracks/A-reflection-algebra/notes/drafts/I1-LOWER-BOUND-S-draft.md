# I-1 component 6 / front 4: copy heads, a computable fragment reaching S, and the transfer at S

2026-12-14 · Claude subagent, Candidate A, continuing A-R998, A-R1001 (`I1-DEEP-TERM-COMPARE-3-draft.md` §5)
and A-R1010 (`I1-NOTATION-S-draft.md`). Rₙ correspondence, Gain2Exact*, SigmaPlusOverlapExist* untouched.
Grades: PROVED (kernel-checked here), EXECUTED (`#eval` output), CONJECTURE.

## Files

All six files are new. No existing file was edited; none is in `Imports.lean`. Base: `2575ed4`.

| File | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/VeblenLink.lean` | 123 | step 1: `Lv (Sd d)`, `Sd`, `B d` in the coordinates `Sec`/`V` of the code notation |
| `lean/LogicUnity/CrossRepo/VeblenLinkBlocks.lean` | 144 | blocks of copy markers over a section base (`Base`, `block`, `block_limit`, `unitB`, `secV`) |
| `lean/LogicUnity/CrossRepo/DeepTermCompare4Next.lean` | 364 | step 2: computable next value of a finitary section above a code (`nextK_spec`) |
| `lean/LogicUnity/CrossRepo/DeepTermCompare4.lean` | 519 | step 3: fragment `InF4`, `nf4_spec`, `cmp4_spec`, `cmp4_rank`, cofinality in S |
| `lean/LogicUnity/CrossRepo/DeepTermCompare4Transfer.lean` | 92 | step 4: transfer at S (semantic cofinality) |
| `lean/LogicUnity/CrossRepo/DeepTermCompare4Example.lean` | 36 | executable checks |

**Check.** `lake build LogicUnity.CrossRepo.DeepTermCompare4Example` completes (3,398 jobs). `lake env lean`
on each of the six files gives no error and no warning. No `sorry`, `admit` or `native_decide`. Every
`#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| 1 | Link: `Lv (Sd d) f l = Sec (d+1) f l` at limits; `Sd (d+1) f a = V f (ω·a :: 0^(d+1)) 0`; base change `Sec (d+1) (deriv h) a = Sec (d+1) h a` (`a ≠ 0`); `B (d+1) g s` = least value of `Sec d f (ω^ω^s)` above `s`; limit iterates of `B (d+1)` step in `Sec (d+1) f α` | PROVED |
| 2 | `block`/`unitB`: copy-marker blocks over an operator sitting over a section `Φ` sit over `Sec (e+1) Φ α`; one more stem read at a unit gives the next value of `Sec e Φ (ω^ω^x)`. No threshold is needed | PROVED |
| 3 | `floor_sub` (general law) and `nextK_spec`: the least value of `V F K` above a code is computable in codes | PROVED |
| 4 | Fragment `InF4` = `InF3` + units over copy forests (copy-headed bodies, non-increasing depths); `nf4_spec`, `cmp4_spec`, `cmp4_rank` | PROVED |
| 5 | `bareUnit d = unit nil (mark nil (bare (d+1)))` has value `φ(ω,0,…,0)` (`d` zeros) and `⨆ = S` (`sup_bareUnit`); all `InF4` values `< S` | PROVED |
| 6 | Transfer: if every `(root (bareUnit d)).rows` is ranked, `CodeLT3` is well-founded on all normal-form codes (order type S) (`wo_S_of_bare_ranked`); also for any root below its value (`acc_code_of_acc_rows_sem`) | PROVED |
| 7 | `InF4` is closed under moves and limits; the cofinality step (R3) through computable normal forms | NOT REACHED (blocked, §5) |
| 8 | Values and comparisons of `bareUnit 0..2`, two-block and same-block forests | EXECUTED |

## 1. The link (`VeblenLink`)

A-R1001 §5 (a) asked for an identification of `Lv (Sd d) f` with the finitary `V F`. It already
existed under other names: A-R47 (`AstraA6.FiniteArityComparison`) proves
`Lv (Sd d) f l = rangeHierarchy (higherDerivative d) f l` at limits and
`Sd (d+1) f a = rangeHierarchy (higherDerivative d) f (ω·a) 0`, and
`AstraA6.FiniteVeblenCoordinates` proves `finiteVeblen (d+1) f (a,0,…,0) = rangeHierarchy … f a`.
`VeblenLink` composes these with `OpusA4.General` (`calibrationG`, `good_all`, `push_value`) and
restates everything in `Sec`/`V`:

* `Lv_limit_eq_Sec`, `Sd_succ_eq_V`, `Sd_zero_eq_V` (rfl);
* `Sec_deriv` (base change, from A-R47's `higherDerivative_stages_absorption`);
* `it_B_limit`: over a calibrated pair `(f,g)`, `it (B (d+1)) α g` steps in `range (Sec (d+1) f α)` (α limit);
* `B_next_Sec`: `B (d+1) g s` is the least value of `Sec d f (ω^ω^s)` above `s`, all `d` (d = 0 via `push_value`);
* `hier_it_succ`: at a successor count the next calibrated fixed point is the next value of `Sec (d+1) f (β+1)`;
* `B_action_zero`: `B (d+1) (action 0) 0 = φ(ω,0,…,0)` (A-R47 (10) in `V` form).

## 2. Blocks over a section base (`VeblenLinkBlocks`)

`Base Φ g`: `g` calibrates `f` with `f = Φ` or `deriv f = Φ`, or `NextRange Φ g`. A stepping
operator is replaced by its calibrated marker `Delta g` (`calibrate_next`); the copy stems
cannot tell (`Good.delta`, and `it T α g = it T (α−1) (T g)` for `α ≥ 1`).

* `block`: `Base Φ g`, `α ≠ 0` ⟹ `Base (Sec (e+1) Φ α) (it (B (e+1)) α g)`; `block_limit` gives
  `NextRange` at limit `α`.
* `unitB`: `B (e+1) g x` = least value of `Sec e Φ (ω^ω^x)` above `x`. At arity 0 the base change
  is `veblenWith f (1+a) = veblenWith (deriv f) a` with `1 + ω^ω^x = ω^ω^x`.
* `secV`: `Sec e (V F (P ++ 0^r)) α = V F (P ++ 0^(r-e-1) ++ α :: 0^e)` for `e+1 ≤ r`.

So a copy forest with non-increasing depths needs no thresholds: each new block fills the next
coordinate of a finitary Veblen base, and equal-depth markers add their counts (`iter_add`).

## 3. Next value above a code (`DeepTermCompare4Next`)

`A K = V F (K.map eval)`. **Floor law** (`floor_sub`, PROVED): if `A ρ ≤ eval s < A (ρ+1)` then
`ρ = 0` or `ρ` is the value of a subterm of `s`. Proof by recursion on `s`: a Cantor node reduces to
its exponent; for an atom, pad both coordinate lists to one length and compare
lexicographically: smaller puts a component of `s` in `[A ρ, A (ρ+1))`; equal gives `ρ` = the
argument; larger contradicts `eval s < A (ρ+1)` by `lt_of_lex`. The least index `ι` with
`eval s < A ι` is not a limit (continuity), so it is among `0, 1, t+1` (`t` a subterm). `iotaK`
picks the least candidate accepted by `less` (correct for `Pre` right sides); `normA` makes
`A ι` a normal form (the atom, or the coordinate or argument it collapses to). `nextK_spec`:
`nextK K s` is Good and its value is the least value of `A K` above `eval s`.

## 4. The fragment (`DeepTermCompare4`)

`nf4` carries a value code, an `FOp3` state (for `InF3` forests), and for **copy forests** a state
`CS = (P, r, e, α, β)`: closed coordinates `P`, `r` zeros to come, open block of depth `e+1` with
count `α`, `β = some b` iff `α = b+1`. Transitions: first marker, same depth (`α += ω^v`), lower
depth (close the block: `P ++ 0^(r-e-2) ++ [α]`). A unit reads `nextK` of one of three lists
(`CS.apply`). The invariant `CInv` (`cinv_first`, `cinv_add`, `cinv_apply`) is the semantic content.

`nf4_spec` (induction over all zones): value correct; forests: InF3 operator or `CInv`; bodies:
stem `Delta`, or `B (e+1)` with value code. Then `cmp4_spec`, `cmp4_rank` as for `cmp3`.

EXECUTED (`DeepTermCompare4Example`):

| term | normal form |
|---|---|
| `bareUnit 0, 1, 2` | φ(ω,0), φ(ω,0,0), φ(ω,0,0,0) |
| marker depth 3 with body value ω, then bare depth 2, unit at nil | φ(ω^ω,0,ω,0,0) |
| two depth-2 markers with body value 1 each | φ(ω·2,0,0,0) |
| copy marker after a node-only marker; depth increase | outside `InF4` |

The second row checks the block rule: the first block gives `Sec 3 F (ω^ω)`; the bare depth-2
marker read at 0 gives the next value of `Sec 1 (Sec 3 F (ω^ω)) (ω)`. The single-marker version
of row 3 equals `bareUnit 2`, as the copy move requires.

## 5. Transfer, and where the computable route stops

`acc_code_of_acc_rows_sem` (PROVED) runs the A-R992 template over **all roots**: leaf, move and
limit calls are handled by `node_leaf_val`, `Move.agree`, `Lim.converges`, with no normal form of
the called root. With `sup_bareUnit` this gives `wo_S_of_bare_ranked`: ranked `root (bareUnit d)`
⟹ well-founded `CodeLT3` on the whole notation for S; `wo_S` closes it through `Term.rank`.

This is weaker than A-R1001's Γ₀ theorem in one respect: there, cofinality (R3) is stated through
`nf3` on a fragment closed under calls, which is what an RCA₀ reading needs. Here R3 is semantic.
The family itself lies in the computable fragment (`root_bare_inF4`), but `InF4` is **not closed
under calls**. Following the call tree of `bareUnit d`: `bare (k+1)` moves to `node (bare k) s`
(in `InF4`); leaf limits give runs of equal markers (in `InF4`); depths fall by one at a time (in
`InF4`) until a body becomes depth 0, `node nil s`. Then the forest is a copy forest followed by
a `Delta` marker, and next by empty-body markers (pending runs) and forest nodes (`mark0`).

**Blocking lemma (not proved).** The A-R1001 threshold calculus relativized to a section base:
for `Base Φ g` (Φ a section `V F (P ++ 0^r)`, `r ≥ 1`), closed forms of `MH g μ`, `Hier (MH g μ) c`,
pending runs and nodes, i.e. `DeepTermCompare3Threshold` (`U_main`, `thmP`, `thmL`, `pending_row`,
`Tf`) with `action 0`/`ω^·` replaced by `g`/`Φ`. The first step is within reach of the present
tools: one depth-0 block over `Base Φ g` with limit count `μ` steps in `veblenWith Φ μ = Sec 0 Φ μ`
(`Relative.relative_main` via `base_cal`; the offset `MH g (1+μ) = MH (Delta g) μ` vanishes for
`μ ≥ ω`). CONJECTURE: with that relativized calculus, `InF3`-over-`Φ` states plus `CS` give a
fragment closed under moves and limits, and R3 through `nf` as in `cofinal3`.

## 6. Effect on I1-PROGRAMME

**Component 6.** The DeepItems comparator now covers copy heads of every depth on copy forests
(the forests of the S stage before depth 0 is reached), with values cofinal in S.
**Component 8 / front 4.** Ranked copy-head patterns `root (bareUnit d)` ⟹ well-founded executable
notation of order type S (semantic cofinality). The computable-cofinality version, and hence
the RCA₀ reading "ATR₀-style theories do not prove these patterns ranked", waits on the blocking
lemma of §5.
