# Closed axioms: a list of conditions for the patterns of closed sets

23 December 2026, Claude lane (Opus 5.6). This first part, section A, was written and committed before any proof and before any test. Everything below it was added later.

## A. The list

A finite structure has n places 0, 1, …, n-1. The relations are those of `fin`, on places:

- a < b, the order of the places;
- S(a,b,c), "a + b = c"; C(p), "closed"; O(p), "p = 1"; I(p), "indecomposable";
- T(x,m,y), "x·m = y for the mark m"; M(p), "mark"; X(a,b), "a and b are consecutive in the sequence 1, ω, ω^ω, …".

z is the first place and o the second. Two abbreviations, both by formulas in the structure:

- N(a,b,c), "(a,b) is the last cut of c": S(a,b,c) and I(b), and S(a',b,c) for no a' < a.
- P(x,m,y), "(x,m) is the last factoring of y": I(y) and T(x,m,y), and T(x',m,y) for no x' < x.

**Format** (about the code of the pattern, not about points)

- F1. Every fact is listed once, in the fixed order, with a sign. Unused arguments of a relation do not matter.
- F2. The places are listed in increasing order: the fact "a < b" is true iff a is before b.

**Zero and one**

1. There are at least two places. O(p) iff p = o. I(o), not I(z), C(z), C(o).

**Every point is built from its parts**

2. Every p ≠ z has a last cut: N(a,b,p) for some a, b. There is only one.
3. N(a,b,p) implies a < p and b ≤ p.
4. C(p) implies p = z or I(p).
5. If I(p): p has a last factoring iff not C(p). There is at most one. P(x,m,p) implies x < p and m ≤ p.

**The order is the one computed from the parts**

6. Let N(a,b,p) and N(c,d,q). If a < c: p < q iff p ≤ c. If a = c: p < q iff b < d.
7. Let P(x,m,p) and P(y,k,q). If x < y: p < q iff p ≤ y. If x = y: p < q iff m < k.
8. Let P(x,m,p), and C(q) with q ≠ z: p < q iff x < q.

**The sums are the right ones, present or absent**

9. S(a,z,c) iff c = a. If I(b): S(z,b,c) iff c = b.
10. Let I(b) and N(a',e,a). If e < b: S(a,b,c) iff S(a',b,c). If b ≤ e: S(a,b,c) iff N(a,b,c).
11. Let N(b',f,b) with b' ≠ z: S(a,b,c) iff there is c' with N(c',f,c) and S(a,b',c').

**The products are the right ones**

12. T(x,m,y) implies M(m). If M(m): T(z,m,y) iff y = z.
13. Let M(m), N(a,b,x) with a ≠ z: T(x,m,y) iff T(a,m,y).
14. Let M(m), I(x), C(x): T(x,m,y) iff P(x,m,y).
15. Let M(m), P(x',k,x). If k < m: T(x,m,y) iff T(x',m,y). If m ≤ k: T(x,m,y) iff P(x,m,y).

**Marks**

16. M(m) implies P(o,m,m).
17. X(a,b) implies: a = o or M(a); M(b); a < b; and no c with M(c) lies between a and b.

Nothing is said about when X must hold: for two neighbouring marks of the pattern both signs are allowed. `open_next` says that the sign has to be given, and F1 does that.

**What is expected**, not yet proved: a structure satisfies the list iff it is the pattern of a finite closed set (`CP true`). The list is finite, and each condition is a first-order statement about the places, with z and o definable. So question 4 of the task would get the answer that a finite list is possible. The conditions 9 to 11 and 12 to 15 are recursions: they lead a sum or product back to one with a smaller part.

**The weaker class** for the comparison: F1, the increasing order, and only "every point is built from its parts": 0 and 1 are there; each p ≠ 0 is a + b with a, b in the structure and I(b); each p with I(p) is closed or x·m. This is `CP true` without its last clause.

---

# Added after the proofs

Grades: [Lean] is in a library module, [computation] was run, [hand] is argued here only, [open] is not known to me. No existing module and not ROADMAP.md is changed. Not audited. Section A is as committed in `ab2ac86`; no condition had to be changed, added or dropped during the proofs. The Lean form is `Axs` (1 to 17) and `Fmt` (F1, F2).

## B. Result

**A finite structure satisfies the list if and only if it is the pattern of a finite closed set** (`ax_iff : Ax D ↔ CP true D`) [Lean]. On structures, without codes: `axs_iff`, for every regular uncountable θ.

| Part | Where | Grade |
|---|---|---|
| A closed set satisfies the list | `axs_of_closed` | [Lean] |
| A structure that satisfies the list is a closed set, with any increasing seeds | `rx_main`, `rx_fs`, `rx_closed` | [Lean] |
| The list is equivalent to `CP true` | `ax_iff` | [Lean] |
| Representation theorem with the list in place of `CP` | `ax_rep` | [Lean] |
| Level `axl` with the list: `Passes`, `Few` | `axl_passes`, `axl_few` | [Lean] |
| Level `wkl` with the weaker class: `Passes`, `Few` | `wkl_passes`, `wkl_few` | [Lean] |
| Occurrence in `wkl`: the list, and enough indices | `wkl_occurs` | [Lean] |
| Some patterns of `wkl` occur in no world | `wkl_not` | [Lean] |
| Carlson's closure `Ca` | not done | [open] |

## C. Weak points

1. **The list was found by looking at the points.** It was written before the proofs, but after the normal form was known, and it follows the normal form step by step. It is independent as a definition, not in its origin.
2. **"Closed", "indecomposable", "mark" and "consecutive" are basic relations of the structure.** The list says how they behave towards order, sum and product. With order, sum and product alone the theorem is not claimed (`closed-sets/NOTE.md`, weak point 2: there different closed sets become isomorphic).
3. **`Passes` for `axl` is not a new proof.** The patterns are the same as those of `clos true`, so the parts come from `closed-sets`, and through it from `fin_passes`, `minY` and `lab_recover`.
4. **The decision procedure for `Ax` in Lean goes through `CP`** (`ax_primrec`). That the list can be checked directly is clear, because all quantifiers run over the places [hand]; no such program was written or run.
5. **Occurrence has little content.** After the list only a count is left, and along an infinite well-order nothing. This is a theorem about how simple the structure is, and no sign of strength.
6. Whether the conditions are independent of each other was not examined. Some may follow from others.
7. Only `Cl`. For `Ca` the last cut need not lie in the set (in {0, 1, 2, ω, ω+2} the last cut of ω+2 is ω+1 and 1, and ω+1 is missing), so conditions 2 and 11 fail as they stand [hand]. It does not come for free.
8. 0 and 1 are demanded. No functions F, no moving maps, no strength, no use in a proof.

## D. The proof

**From the points to the list.** N is "last cut" (`n_iff`) and P is "last factoring" (`p_iff`) in the sense of the points, because the set is closed. Then each condition is a law about points: `last_lt`, `last_lt_same`, `fac_lt`, `fac_lt_same`, `fac_closed` for the order, `add_absorb`, `last_glue` for sums, `mul_absorb`, `fac_glue`, `mul_head` for products.

**From the list to the points.**
1. Marks get numbers (`nu`): from one mark to the next the number grows by 1 if X holds, and by 2 if not. So X is right (`nu_iff`), whatever signs were given.
2. The point of a place is computed from its parts (`rx`): 0, 1, sum, product, or a seed for a closed place after 1.
3. By induction on the place, the parts of the point are the points of the parts, and the order is right (`rx_main`). Conditions 6 to 8 do the order.
4. Then all relations agree, present or absent (`rx_fs`). Conditions 9 to 11 do the sums, by induction on b and then on a; 12 to 15 do the products, by induction on x.

## E. The questions

**1. The list.** Section A.

**2. The theorem.** `axs_iff`, `ax_iff`. For `Cl` only.

**3. Which level is better?** `axl`, the one with the full list.
- In `axl` every pattern is a closed set, and the representation theorem holds. The only question of occurrence is the number of indices: D occurs in w iff w is infinite or has at least as many indices as D has closed places after 1 (`axl_occurs_iff`).
- In `wkl` occurrence is a real question, and it is decided by a criterion on the pattern (`wkl_occurs`). But the criterion is the list itself plus the same count. The additional patterns have no copy anywhere, for example the one in which every fact is called true (`wkl_not`). They add no copies and spoil "every pattern is a closed set".
- `wkl` is useful as a check: it shows that the test does not depend on putting occurrence into the class. `mid_passes` says this for every primitive recursive class between the two.

**4. Is a finite list possible?** Yes. `Axs` is a finite list of first-order conditions on the finite ordered structure, with z and o definable. The recursion in the order, the sums and the products needs no axiom scheme, because each condition leads back to the next smaller part inside the structure. Marks far apart are no obstacle: the relations only tell whether two marks are consecutive, so a gap can always be realized by leaving out one mark. The list contains "for all there is" conditions (2, 5, 11). A list of purely universal conditions is impossible for closed sets, because a part of a closed set need not be closed, even if it keeps 0 and 1: {0, 1, ω, ω+1} is closed, {0, 1, ω+1} is not [hand; compare `clos_not_omit`].

**5. For decision 7.** Proposed sentence: "The class is now independently specified: `Ax` is a finite list of first-order conditions on a finite structure, its definition mentions no ordinal, no name and no copy, and `ax_rep` proves that it describes exactly the finite closed sets." The first part was checked: the definition `Ax` uses, of this project, only `Dat`, `Cd`, `Tr`, `Fs`, `Fmt`, `fsD`, `Axs` (`scratch/Ax.log`) [computation].

What a sceptical reader would still object:
- The list was read off the normal form (weak point 1). An axiomatization that somebody finds natural without knowing the points would be more convincing.
- Five of the eight relations ("closed", "= 1", "indecomposable", "mark", "consecutive") are predicates read off the points; they are not defined from order, sum and product (weak point 2).
- The theorem shows that the calculus is simple. In a calculus with strength the corresponding question, which finite structures occur, is the hard part; here a first-order list answers it.
- Everything is for order, sums and marks. Nothing follows for moving maps.

## F. Modules

| Module | Content |
|---|---|
| `RoadCrossRootMainMeasClaxDef` | laws of the points, `Fs`, `Axs`, `axs_of_closed` |
| `RoadCrossRootMainMeasClaxReal` | `nu`, `rx`, `rx_main`, `rx_fs`, `rx_closed`, `axs_iff` |
| `RoadCrossRootMainBenchClaxDef` | `Fmt`, `Ax`, `ax_iff`, `ax_rep`, `mid`, `axl`, `wkl`, `occ_list`, `wkl_occurs`, `wkl_not` |

Built with `tools/build.sh`, exit 0 (`scratch/build-summary-1.log` to `-3.log`). 265 declarations, only `propext`, `Classical.choice`, `Quot.sound`; no clash of names with the other benchmark modules (`scratch/Ax.lean`, `Ax.log`).

## G. Open

- A list for Carlson's closure `Ca`.
- Which conditions follow from the others.
- A shorter list, or one with fewer basic relations: can "closed" and "indecomposable" be defined from the rest inside a closed set?

## H. Proposed text for ROADMAP.md

> **Closed sets, the list of conditions [Lean, not audited].** `Ax` is a finite list of first-order conditions on a finite structure with order, sums and marks (note `agents-2026-12-23/closed-axioms/NOTE.md`, section A, written before the proofs). `ax_iff`: a structure satisfies it if and only if it is the pattern of a finite closed set. `ax_rep` is the representation theorem with the list; the level `axl` passes the test and has F. In the level `wkl`, with the weaker class "every point is built from its parts", a pattern occurs in a world if and only if it satisfies the list and the world has enough indices. This closes weak point 1 of `closed-sets`. Limits: only the closure under the parts of the normal form, not Carlson's; the list was read off the normal form; no moving maps, no strength.
