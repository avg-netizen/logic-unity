# I-1 component 6 (draft 3): thresholds, and a lower bound at Γ₀

2026-12-14 · Claude subagent, component 6 lane (comparison) and front 4 (lower bounds),
continuing A-R998 and `I1-DEEP-TERM-COMPARE-2-draft.md`. Candidate A only.
Grades: PROVED (kernel-checked here), EXECUTED (`#eval` output), CONJECTURE.

## Files

All six files are new. No existing file was edited; none is in `Imports.lean`.

| File | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/DeepTermCompare3Threshold.lean` | 359 | semantic layer: least operators `G o`, threshold operators `Tf o τ c`, closed forms after a nonempty forest |
| `lean/LogicUnity/CrossRepo/DeepTermCompare3.lean` | 432 | fragment `InF3`, symbolic states `FOp3`, `nfp3_spec`, `cmp3_spec`, `cmp3_rank` |
| `lean/LogicUnity/CrossRepo/DeepTermCompare3Cofinal.lean` | 244 | closure under moves and limits, cofinality, transfer, the family `pend`, `wo_L2_of_pend_ranked` |
| `lean/LogicUnity/CrossRepo/DeepTermCompare3Gamma.lean` | 109 | binary Veblen codes have order type exactly Γ₀ (`L2_range`) |
| `lean/LogicUnity/CrossRepo/DeepTermCompare3Copy.lean` | 51 | the bare copy head `copy nil nil` at a unit, after any `InF3` forest |
| `lean/LogicUnity/CrossRepo/DeepTermCompare3Example.lean` | 50 | executable checks |

**Check.** `lake build LogicUnity.CrossRepo.DeepTermCompare3Example LogicUnity.CrossRepo.DeepTermCompare3Gamma`
completes (3,393 jobs). `lake env lean` on each of the five main files gives no error and
no warning. No `sorry`, `admit` or `native_decide`. Every `#print axioms` lists only
`propext`, `Classical.choice`, `Quot.sound` (some fewer).

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| 1 | Markers after a nonempty forest: closed forms at every level, with threshold `max τ c` (`thmP`, `thmL`, `pending_row`, `limit_markers`) | PROVED |
| 2 | Fragment `InF3` (all of DeepItems without `copy`, `omega`, `om`, `kf`) ⊋ `InF2`; computable normal form and comparison agreeing with `Term.eval` (`nfp3_spec`, `cmp3_spec`), exact ranks of `t.rows` (`cmp3_rank`) | PROVED |
| 3 | Gemini's counterexample to the 3-tuple state reproduced: values ζ₀ and φ(2,ω) | EXECUTED; values PROVED by `nfp3_spec` |
| 4 | `InF3` is closed under `Move` and `Lim` (`InF2` is not); cofinality and transfer (`cofinal3`, `acc_code_of_acc_rows3`) | PROVED |
| 5 | `wo_L2_of_pend_ranked`: if the patterns `(root (pend j)).rows` are ranked, the executable code order is well-founded on the binary Veblen notation, whose order type is exactly Γ₀ (`L2_range`) | PROVED |
| 6 | `pend` values are cofinal in Γ₀ (`pend_sup`) | PROVED |
| 7 | Every `InF3` value is below Γ₀ (so sup `InF3` = Γ₀) | CONJECTURE (≥ is item 6) |
| 8 | The first copy head `copy nil nil` (stem `B 1 = push`) at a unit, after any `InF3` forest: value computable in binary codes (`bare1_val`) | PROVED |
| 9 | Copy heads beyond that point (`B d`, d ≥ 2; nodes or markers after a copy marker), the notation map on the S-stage call tree, and the lower bound at S | not reached (§5) |

## 1. Thresholds (`DeepTermCompare3Threshold`)

`G o t := sInf (FPc o t)` is the least common fixed point of the `φ_j`, `j < o`, above
`t` (`G_least`); any operator with that property equals `G o` (`eq_G`). In this
notation `relative_main` reads (`U_main`): `Hier (MH (action 0) i) 1 = G (1+i)` for `i`
not a limit, and `MH (action 0) i = G (1+i)` for `i` a limit.

A forest of the fragment that is not a run of empty markers has an operator of the form

  `Tf o τ c x = Hier (G o) c (max x τ)`, `o ≠ 0`.

Nodes only raise `c` (`hier_Tf`: a threshold on the argument commutes with `Hier`,
`hier_max`). A marker over `F = Tf (1+i) τ c` gives (PROVED):

* `thmP`: for `μ ≥ 1` with `i + μ` not a limit,
  `Hier (MH F μ) 1 x = G (1+i+μ) (max x (max τ c))`;
* `thmL`: for `l` a limit, `MH F l x = G (1+i+l) (max x (max τ c))`.

Proof. Above `τ' = max τ c`, `Delta F` coincides with `MH (action 0) (i+1)`
(`delta_agree`; the index `c + ω^y` is absorbed into `ω^y` once `y > c`), and agreement
above a point passes through `Hier` and `MH` (`hier_agree`, `mh_agree`). So `μ ≥ 1`
markers over `F` coincide with `MH (action 0) (i+μ)` above `τ'` (`mh_Tf_agree`). One
marker already lands above `τ'` (`delta_pos`: the value is at least `c + ω^y`).
Below `τ'`, monotonicity (`MH_mono`, `Hier_mono`) bounds the value by its value at
`τ'+1`, and `G (τ'+1) = G τ'` (`G_succ`). For the lower bound at a limit, each
`MH F (ν+1) x` dominates `MH (action 0) (i+ν) (τ'+1)`.

So the new threshold is the old threshold together with the index reached before the
marker. This is the rule `Delta: (a, τ_prev, c_prev, c) ↦ (a+1, max(τ_prev, c_prev), c, 0)`
of the A-R995 addendum, now PROVED at every level, transfinite levels `o + ω^v`
included. The 3-tuple state of draft 1 loses `c_prev` while a run of markers is
pending; the 4-tuple keeps it.

## 2. The fragment and the comparison (`DeepTermCompare3`)

`InF3`: `nil`, `node`, `unit`, `mark l b` with any `InF3` forest `l` and an `InF3` body
`b` (so `b` is node-only). Forest operators are tracked by

* `Q n` = `MH (action 0) n` (empty markers after the empty forest; `Q 0` = `action 0`);
* `T o τ c` = `Tf o τ c`;
* `P o τ c k` = `MH (Tf o τ c) (k+1)` (a pending run of empty markers).

Transitions, all with `Code` components:

| state | node (adds `ω^s`, `1+c'' = ω^s`) | marker, body 0 | marker, body `v ≥ 1` |
|---|---|---|---|
| `Q n` | `T (n+1) 0 c''` | `Q (n+1)` | `T (ω^v) 0 0` |
| `T o τ c` | `T o τ (c+ω^s)` | `P o τ c 0` | `T (o+ω^v) (max τ c) 0` |
| `P o τ c k` | `T (o+k+1) (max τ c) c''` | `P o τ c (k+1)` | `T (o+ω^v) (max τ c) 0` |

Values (`FOp3.apply`) are `stepAt` (= `φ_o(ι_o(·) + ω^c)`, from draft 2) at the argument
`max x τ`. `FOp3.add_spec`, `mark_spec`, `apply_spec` prove each line; `nfp3_spec` is the
induction over all zones. `cmp3_spec`: `cmp3 t u = compare t.eval.val u.eval.val` on
`InF3`; `cmp3_rank`: same for exact ranks of `t.rows`; `inF2_sub`: `InF2 ⊆ InF3`.

EXECUTED (`DeepTermCompare3Example`):

| term | normal form |
|---|---|
| `unit nil (mark (mark (node nil nil) nil) nil)` (memo's first forest) | φ(2,0) = ζ₀ |
| `unit nil (mark (node (mark nil nil) nil) nil)` (memo's second forest) | φ(2,ω) |
| `unit nil (node (mark (node nil z0) nil) nil)`, `z0` of value ζ₀ | φ(2,1) (threshold binds: without it ζ₀) |
| `pend 1`, `pend 2`, `pend 3` | φ(ω,0), φ(φ(ω,0),0), φ(φ(φ(ω,0),0),0) |
| bare copy head after `nil`; after `node nil z0`, read at ζ₀ | φ(ω,0); φ(ζ₀,0) |

## 3. Lower bound at Γ₀ (`DeepTermCompare3Cofinal`, `DeepTermCompare3Gamma`)

Template of A-R992 §2 / `DeepTermCompareCofinal`:

* (R1) notation: `FiniteArityVeblenCode` normal forms with the executable `less` (`CodeLT3`);
* (R2) map: `nf3 : Roots → Code`, computable;
* (R3) `cofinal3`: every normal form below `nf3 x` is dominated by `nf3 y` for an
  `InF3` root `y` reached from `x.rows` by a nonempty chain of literal calls.

(R3) needs closure: `move_inF3` (the empty-body move `mark l nil → node l s` needs the
owner `s` in the fragment, which it is) and `lim_inF3` (the marker leaf limit gives
markers after markers, which is why `InF2` did not suffice).

`pend 0 = nil`, `pend (j+1) = unit (pend j) (mark nil (node nil (pend j)))`; its values
are `pendSeq j` (`pend_val`), the pending-copy sequence of `MarkerHier`, cofinal in Γ₀.
`lt_gamSeq`: every binary normal form (`L2`) lies below `gamSeq (height2 a)`.
`surj_L2`: every ordinal below Γ₀ is the value of an `L2` normal form (Veblen normal form
via Mathlib's `invVeblen₁`/`invVeblen₂` and Cantor normal form; a fixed point of
`φ(·,0)` below Γ₀ is excluded by `mem_range_gamma`). With `eq_spec` this makes the `L2`
codes an order isomorphism onto Γ₀.

**Theorem (PROVED, `wo_L2_of_pend_ranked`).** If every pattern `(root (pend j)).rows` is
accessible in the literal call relation (on valid patterns: ranked), then `CodeLT3` is
well-founded on all `L2` normal forms: a computable notation of order type Γ₀.
`wo_L2` closes it unconditionally through `Term.rank`.

Caveat, unchanged from A-R992/A-R995: `less` is proved correct through ordinal values,
so the conclusion is also provable directly in Lean. The content is the route: call-tree
accessibility, computable maps, and a cofinality lemma stated in syntax, codes and
`less`. For the RCA₀ reading, `less` as a linear order on syntax alone is still not
formalized.

Reading (CONJECTURE, paper level): replayed over RCA₀, this gives
RCA₀ ⊢ (∀ j, Ranked(root(pend j))) → WO(φ-notation for Γ₀), so ATR₀ does not prove
the `pend` patterns ranked — the Γ₀ analogue of the SVO conjecture of A-R992.

## 4. The first copy head (`DeepTermCompare3Copy`)

`copy nil nil` acts as `x ↦ MH g (ω^ω^x) x` (`bare1_act`). At a unit reading it after an
`InF3` forest, that is the `FOp3` marker step with body value `ω^x`, so
`unit i (mark l (copy nil nil))` has value `((nfp3 l).2.mark (power (nf3 i))).apply (nf3 i)`
(`bare1_val`, PROVED). This is the first stage `B 1 (action 0) 0 = φ(ω,0)` of the S
sequence, now after any threshold forest. By inspection of `Move`/`Lim` (not
formalized), `unit i (mark l (copy nil nil))` has one move, to
`unit i (mark l (node nil i))` in `InF3`, and no limit, so adding these units to
`InF3` would keep the closure of §3.

## 5. Not reached: the S stage

The S stage enters through `.omega → unit nil (mark nil (bare (2^m)))`. Along its call
tree:

* `bare d` moves to `node (bare (d-1)) s`: bodies with stem `B k` and nodes after it;
* a marker with such a body acts by `it (B k) (ω^v)` on the incoming operator.

From `B 2` on, and already for any node or marker after a `B 1` marker, the closed
forms are ternary and higher: `Hier (push g) 1` is the next fixed point of
`x ↦ φ(x,0)` (`push_calibrates`), and `OpusA4.Good (Sd d) (B (d+1))` gives the
calibration of `B (d+1)` against `Lv (Sd d)`. What is missing:

* (a) an identification of `Lv (Sd d) f` (and `veblenWith` over `diagonal`) with the
  finitary `V F` of `FiniteArityVeblen`, i.e. `φ(1,0,…,0,β)` levels as codes;
* (b) threshold versions of (a) (as §1 did for `MH`): the operators after a copy marker
  are calibrated only above a threshold;
* (c) nodes under a copy head (`deepStem`, from `om`/`kf`; `DeepCalibration` reduces
  them to `lit`, i.e. `E β`), not needed for the S stage itself.

With (a)–(b), the fragment "InF3 plus bodies `bare k` followed by nodes" is closed
under moves and limits by the same argument as §3, and the S lower bound would follow
by the same transfer. Surjectivity onto S (every ordinal below S has a code) stays a
CONJECTURE; it holds below Γ₀ (§3).

## 6. Effect on I1-PROGRAMME

**Component 6.** The DeepItems comparator now covers every term without copy heads,
`omega`, `om`, `kf` (markers after nonempty forests included), with the threshold rule
proved; plus the first copy head at a unit.

**Component 8 / front 4.** First lower bound beyond ζ₀ through the call-tree route:
ranked `pend` patterns ⟹ well-foundedness of a computable notation of order type Γ₀.
The S stage remains open (§5).

**No overlap.** DeepRequests, NormalizedCoverings and reflection certificates are
untouched.
