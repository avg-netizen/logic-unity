# audit-front: second reader for movers-front, tower-rule, tower-orders and card-los

23 December 2026. No module was changed. Grades: [Lean] = own check in `scratch/` or theorem of the lane; [hand] = argument on paper; [computation] = search in a box, no proof.

## What is wrong or too strong

No false theorem and no empty reading was found. The points are in the sentences.

1. **ROADMAP, row on one measure: "It can fail at a cardinal, depending on the universe" stands before a list graded [Lean].** In Lean there is no universe without hypotheses in which it fails or in which it never fails. The failure is conditional (`aleph_fails`: L_δ[V] correct about cardinals between ℵ_α and δ; `inner_fails`: every set is in some L_d[V]). The other side is a conclusion by hand from sources; `card-los/NOTE.md`, section 4, says that the sentence itself was not found in a text. ROADMAP says only "taken from sources, indirectly". The note marks it as what it is, in "Weak or missing" 1 and in section 4. Corrections 5 and 8.
2. **ROADMAP, same place: `measure_first` "for a normal measure on all subsets"** leaves out its second hypothesis: every set is in some L_d[V]. Correction 7.
3. **ROADMAP, TRACK A: "the pieces behind a mark are exactly the patterns without a chain of n+2 points in the relation R₂ (`low_iff`)".** This is the definition of a piece (`Piece.low`), not the theorem. `low_iff` says that these are exactly the patterns whose least copy lies below the first mark, `block n`. EXPOSITION has it right. Correction 2.
4. **ROADMAP on moving maps: "the list can change with the ordinal, at finitely many computed places".** `same_front` gives an upper bound: it can change *only* there. The same in `movers-front/NOTE.md`: "So the list changes at finitely many ordinals". Corrections 1 and 9.
5. `movers_uniform` does not state how names are compared. That names are compared by a computable test (`leB`) is in `movers_front_all` (part of `Level.Front`). No correction needed, the ROADMAP names both.

## Not checked

- Proofs in part B, except `low_iff`, `tower_rule` with `least_with_marks`, `shove_least`, the family module and the cardinal modules `Card` and `Hold`, which I read; the rest by statement. In particular not `extract_correct`, `Plan.program`, `ult_count`, `ult_no`, `stage_no`, `sing_refl`.
- The older theorems that `movers-front` uses (`ext_iff`, `minimal_finite`, `closed_least`) beyond their statements.
- The comparison program of the library used in `locate`, and so the clause "searches without a computed bound".
- The sources quoted in `card-los/NOTE.md`, section 4. The [hand] remark on fixed points there ("Weak or missing" 2).
- Whether every critical name over ℕ is a mark (row 20): left alone, as asked. Kernel replay: not repeated.

## A. movers-front

**1. `reduce`, `cop_iff`, `Cop`.** Read line by line, no error. `Cop α G ρ` is: ρ strictly increasing, all values below α, and for each map and each pair (i, j) in it: i ≤ j, ρ j + (α − ρ i) ≤ α, and ρ j + (ρ i' − ρ i) ≤ ρ j' for each later pair (i', j') of the same map. That is the right side of `ext_iff`, so `copy_iff` is an equivalence with a copy of `movers f hf`: a strictly increasing choice of points for which each map extends to a strictly increasing map α → α. The case i = i' makes each map a function. `minimal_iff` carries minimality over in both directions.

**2. `Front`, `Occ`, `Names`.** Met without an empty reading. The entries of the list are minimal copies and each copy lies above one of them, so the list has exactly the minimal copies. The naming in `movers_uniform` is one fixed map: `nu α w` is the ordinal `vl w`, if it is below α. It does not depend on the pattern, and on the world only through the bound α. So the list gives the ordinals themselves. A pattern that does not occur gets the empty list, so `Occ` follows.
A remark on the definition, not on the theorem: `Level.Front` allows any ν, also one that is chosen for the world and codes the pattern. A proof of `Front` alone, with such names, would say little more than how many minimal copies there are and how their points compare. Here `movers_uniform` and `front_sound` say more.

**3. "One program".** Right with the code of α as input. `Code (some w) α` means α = `vl w`; `Code none α` means α ≥ ω^ω. Each α has a code (`exists_code`), and an α < ω^ω has several. No program finds the code from another description of α; the note says this. From ω^ω on the input is one symbol, and for a pattern with m seeds the answer is constant already from ω^(lev m + 1) on (`high_front`).

Small patterns [Lean, `scratch/Small.lean`; the same by an own search, `scratch/small.py`]:

| pattern | along ω | along ω·2 | along ω² |
|---|---|---|---|
| `exD`: 4 seeds, 0 ↦ 1 with 3 ↦ 3; 2 ↦ 3 | none (`exD_omega`) | least copy 0, 1, ω, ω+1 (`exD_least`) | least copy 0, 1, 2, ω (`exD_least`) |
| own, `E`: 3 seeds, 0 ↦ 1 with 2 ↦ 2; 1 ↦ 2 | none (`E_omega`) | none (`E_two`) | least copy 0, 1, ω (`E_sq`) |

By hand for `E`: the first map gives ρ₀ + (ρ₁ − ρ₀)·ω ≤ ρ₂, so ρ₂ ≥ ω. The second gives ρ₁ + (ρ₂ − ρ₁)·ω ≤ α. Along ω·2: if ρ₁ is finite, then ρ₂ − ρ₁ ≥ ω and α ≥ ω²; if ρ₀ is finite and ρ₁ is not, then ρ₂ ≥ ω²; if ρ₀ ≥ ω, then ρ₂ ≥ ω·2. So here even occurrence begins only at some ordinal above ω·2.
The note's remark that two worlds can disagree on a pattern with a least copy in both is right (`not_same`): place 2 of `exD` is at most place 3 of four seeds without maps along ω², and not along ω·2.

**`closed_bound`.** The theorem states `Gaps (filled D P e) e`, that the pattern occurs, that `pl e ∘ P` is a copy of D below the given one, and the bounds. The words "least copy" and "closed" need `closed_least` and the definition of `Closed`; "contains D" is the definition of `filled`. So the sentence in the note is right, with these.

## B. The other lanes

- **tower-rule.** `low_iff`: right as stated in the note and in EXPOSITION. `tower_rule`: for each diagram over ℕ with the marks 0, …, k−1 the pattern has `val` as least copy, the rule keeps and reflects both relations, values move by `shove`. `shove_least`: least among all strictly increasing maps with these values on the marks, no relation has to be kept. `tower_laws`: `Frame`, `Least`, only the marks become marks, `Laws` fails, for each n.
- **tower-orders.** `locate_iff`: decides whether some strictly increasing map moves the name, the same as whether the omission of 0 does. `towerOrd_frame`: all fields of `OrdLaws` except `reached`. The laws on marks, omissions and words are those of the critical names, carried over, since these are the marks by definition; ROADMAP and EXPOSITION say "side by side". `towerOrd_whole`: right. `towered_into`: for names below the end of the marks only; the note says so, and claims nothing about onto.
- **card-los.** `next_iff`: exact, for a cardinal δ > κ and I ≠ ∅, for Łoś's theorem and for M → M_I. `aleph_fails`, `inner_fails`, `sing_los`, `one_step`: as in the note. `inner_fails` and `sing_los` assume that V is normal at all levels; for a cardinal δ > κ this is no loss (`normal_up`). "So if δ is regular in L[V]" for `reg_los` is a short step by hand from the statement in Lean.
- **EXPOSITION.md.** The sentences on the third action, on the law in place of law 5 and on all linear orders agree with the theorems. No correction. There is nothing on movers-front or card-los in it.

## Corrections

Each old sentence occurs exactly once in its file. 1–8 are for ROADMAP.md, 9 is for the owner of `movers-front/NOTE.md`.

1. Old: with one primitive recursive program for all of them that gets the pattern and a code of the ordinal (`movers_front_all`, `movers_uniform`) [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/movers-front/NOTE.md`]; the list can change with the ordinal, at finitely many computed places (`same_front`, `exD_least`).
   New: with one primitive recursive program for all of them that gets the pattern and a code of the ordinal (`movers_front_all`, `movers_uniform`; one code for all ordinals from ω^ω on) [Lean, second reader: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/movers-front/NOTE.md`]; the list can change with the ordinal, but only at finitely many computed places (`same_front`, `exD_least`).
2. Old: the pieces behind a mark are exactly the patterns without a chain of n+2 points in the relation R₂ (`low_iff`)
   New: the pieces behind a mark are the patterns without a chain of n+2 points in the relation R₂, and these are exactly the patterns whose least copy lies below the first mark (`low_iff`)
3. Old: [Lean, not audited; `lanes/main/agents-2026-12-23/tower-orders/NOTE.md`]
   New: [Lean, second reader for the statements: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/tower-orders/NOTE.md`]
4. Old: [Lean, audit 31 for the action; the rule not audited; `lanes/main/agents-2026-12-23/tower-rule/NOTE.md`]
   New: [Lean, audit 31 for the action; second reader for the statements of the rule: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/tower-rule/NOTE.md`]
5. Old: It can fail at a cardinal, depending on the universe: at a cardinal δ > κ it fails exactly if
   New: Whether it fails at some cardinal seems to depend on the universe (in Lean only under the hypotheses named here; the other side is the last sentence of this part): at a cardinal δ > κ it fails exactly if
6. Old: where it holds (`sing_los`) [Lean, not audited; `lanes/main/agents-2026-12-23/card-los/NOTE.md`]
   New: where it holds (`sing_los`) [Lean, second reader for the statements: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/card-los/NOTE.md`]
7. Old: `measure_first` for a normal measure on all subsets)
   New: `measure_first` for a normal measure on all subsets, if every set is in some L_d[V])
8. Old: that V normal on all subsets of κ alone gives no example in some universes is taken from sources, indirectly.
   New: that V normal on all subsets of κ alone gives no example in some universes is concluded by hand from sources that were read only indirectly; the sentence itself was not found in a text, and it is not in Lean.
9. Old: So the list changes at finitely many ordinals.
   New: So the list can change only at finitely many ordinals.

## Checks

- `scratch/Small.lean`: exit 0; axioms propext, Classical.choice, Quot.sound; no `sorry`.
- `scratch/Axioms.lean`: 31 main theorems of the four lanes, exit 0, the same three axioms.
- The `.olean` files of the 22 modules are newer than their sources, and the sources are committed without change.
- `scratch/small.py`: own search with coefficients at most 3 below ω²; it agrees with the table.
