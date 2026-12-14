# Higman/Kruskal termination for Qi's raw calls — draft

2026-12-14 · Claude subagent (lane: idea 5a of `I1-REGIMES-SWEEP-draft.md`). Candidate A,
rank existence (component 4), with a bearing on component 5 (WQO). Grades: **PROVED** (Lean,
standard axioms, no `sorry`, no `native_decide`), **PROVED-paper**, **EXECUTED** (bounded
computation), **CONJECTURE**.

Files: `code/i1_higman_termination.py` (candidates, raw / spine / M-collapsed searches),
`code/i1_higman_ladder_probe.py` (single-call statistics and the ladder test),
`lean/LogicUnity/CrossRepo/HigmanTermination.lean`.

## 1. The principle, and what it costs

**PROVED** `acc_of_wqo_certificate`: let `le` be a WQO on a call-closed class `V`. If no chain
`a →⁺ b` inside `V` has `le a b`, then every element of `V` is accessible.
`ranked_of_wqo_certificate` instantiates it at `StepR rawStep` on `Valid` patterns, using
`raw_call_valid` and `ranked_iff_acc`. So any such certificate gives rank existence in ZFC.

**PROVED-paper (calibration).** Each call path P = P₀ → P₁ → … → P_k is a bad sequence for
`le`. The call tree of P therefore embeds, extensions preserved, into the tree of bad
sequences below ⟨P⟩. Qi's rank is bounded by call-tree height (lim = sup, succ = +1, del and M
equal). So

  rank(P) ≤ ht_call(P) ≤ ht_Bad(⟨P⟩) < o(le),

where o is the maximal order type. It equals the height of the bad-sequence tree (de Jongh–Parikh /
Schmidt, **RECALLED**). Any certificate therefore needs o(le) > every rank of a valid pattern.
In Lean, the first BO stage has rank SVO and the 8-row witness has rank ≥ L(1)
(A-R992, `I1-LOWER-BOUNDS-draft.md` §4; component 8). `I1-LOWER-BOUNDS-draft.md` places
L(1) above SVO. So o(le) > SVO. This gives two consequences:

* Higman-type candidates (labels in ℕᵏ × finite; o < ε₀, **RECALLED**) are ruled out
  a priori.
* Unlabelled Kruskal (o = ϑΩ^ω = SVO, **RECALLED**) is ruled out a priori.

Kruskal with finitely many labels, and finite intersections of such, are not excluded by known
Lean facts, since L(1) has not been placed against ϑ(Ω^ω·k). If Qi's r(p_BO) = ψ₀(Ω_ω) holds
(open), only gap-type orders with unbounded labels, or stronger ones, can certify p_BO.

## 2. Candidates

Rows 1–2 (the base) are ignored. Row labels:
* **ls** = (length, step), product order;
* **ms** = base entries (names < 3) by equality, plus (length, step) by product order. This
  is a WQO outright.
* **eq** = (length, step, base entries) by equality. It is a WQO only on bounded shapes. In
  every run the longest row had at most 13 entries.
* **word** = Higman on the entry word (base names exact, D(i−x) for the others) × step.

Pointer forests: row r hangs under the row named by
* up = s[−3];
* cut = s[l−1] (lower cut);
* crit = s[0];
* hi = s[l];
* up2 = s[−4].

A row hangs at the root when that name is < 3 or ≥ r. Embeddings are planar, homeomorphic and
inf-preserving. **mark** means the last row must go to the last row. **G** is Friedman's gap
condition, with labels compared by equality (step, or length); **G\*** adds the root gap.

The refinements (d):
* **X** = K.up ∧ K.cut;
* **X5** = all five forests;
* **T.copy**: row r is the tree node(r, [T(a)…T(b)]) over the interval Copied would copy were
  r last, so a = s[−l−2] and b = s[−l−1]−1;
* **XT** = T.copy ∧ X5.

Intersections of WQOs are WQOs (Ramsey), and so are pullbacks of WQOs.

## 3. First embeddings found (EXECUTED)

Runs:
* `raw 10 40 2 3000` (all candidates);
* `raw 14 40 3 1500` (74,024 nodes: census k ≤ 3 + 14 long tapes);
* `raw 16 150 0 3000` (long tapes only);
* `one 3` (every single call, E(1..3));
* `mnf 12 60 2 1500`;
* `spine 8 30 2 800` and `spine 10 40 3 600` (449,905 nodes).

Rows are shown above the base.

| candidate | first P →⁺ Q with P ⊴ Q | calls |
|---|---|---|
| H.ls, K.up.ls, K.cut.ls, G/G\* (step) | (2,3,4)/1 → M → (0,1,3,4)/1 | 1 |
| G/G\*.up.len | (1,2,3,4)/1 → M → (0,2,3,4)/1 | 1 |
| H.word | (0,1,2,3,4)/2 (2,3,4,5)/1 → M → (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,1,2,3,4,5,6)/3 | 1 |
| H.ms, H.eq | (0,3,4)/1 (3,4,5)/1 (4,5,6)/1 → M → (0,3,4)/1 (3,4,5)/1 (3,5,6)/1 | 1 |
| K.up.ms/eq/mark | P_EP: (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,6,7)/1 → M → (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (0,1,2,4,6,7)/3 (4,6,7,8)/1 | 1 |
| K.cut.ms/eq/mark, K.crit.mark, K.up2.mark, T.copy.eq/ms | (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,1,2,4,5,6)/3 → E1 → (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 | 1 |
| X.ms | (0,1,2,3,4)/2 (2,3,4,5)/1 (0,1,2,5,6)/2 (0,1,2,5,6,7)/3 (5,6,7,8)/1 (5,6,7,8,9)/2 (7,8,9,10)/1 → M → … (5,6,7,8,9)/2 (5,6,7,8,9,10)/3 (5,6,7,8,9,10,11)/3 | 1 |
| X.eq | 16-row census-3 descendant, one M (ladder; rows in the script output) | 1 |
| X.mark | P = (2,3,4)/1 (0,1,2,3,4,5)/3 (0,1,2,3,4,5,6)/3 (2,6,7)/1 (0,1,2,6,7,8)/3 (6,7,8,9)/1 (8,9,10)/1 (6,7,8,9,10,11)/3 (8,11,12)/1 (6,7,12,13)/1 (12,13,14)/1 (6,7,12,13,14,15)/3 (6,7,15,16)/1 (15,16,17)/1 (6,7,15,16,17,18)/3 → M → Q = P.dropLast · (0,1,2,16,17,18)/3 (16,17,18,19)/1 (18,19,20)/1 (16,17,18,19,20,21)/3 (18,21,22)/1 (16,17,22,23)/1 (22,23,24)/1 (16,17,22,23,24,25)/3 | 1 |
| X5.mark | P = (0,1,2,3,4)/2 (0,1,2,4,5)/2 (2,4,5,6)/1 (0,1,2,5,6,7)/3 (0,1,2,4,5,6,7,8)/4 (0,1,2,4,5,6,8,9)/4 (0,1,2,4,5,6,9,10)/4 (5,6,10,11)/1 (0,1,2,10,11,12)/3 (0,1,2,4,10,11,12,13)/4 (0,1,2,4,10,11,13,14)/4 (10,11,14,15)/1 (10,11,14,15,16)/2 → M.M → Q = P with its last row replaced by (0,1,2,14,15,16)/3 (0,1,2,4,14,15,16,17)/4 (14,15,17,18)/1 (14,15,17,18,19)/2 | 2 |
| XT.mark | census-3 descendant, 24 rows ending (8,13,23,25,26)/2 (24,26,27)/1 → M.M → 34 rows ending (23,27,33,35,36)/2 (34,36,37)/1 (rows in the script output) | 2 |
| X5.mark, XT.mark (long tapes only) | tape(flatTerm 1, 1) → M.M.M.E2 | 4 |
| M-collapsed: K.up.mark, X.mark, X5.mark, XT.mark | compact 2 → (E1+M²).(E1+M³).(E1+M³): limit row (0,1,2,13,14,15)/3 reappears as (0,1,2,25,26,27)/3 | 3 |
| spine: S.last, S.chain, S.tree (ls) | (1,3,4)/1 → M, cut 3 → (0,3,4)/1 | 1 |
| spine: S.X.mark | 12-row census-3 tape → M, cut 17; last (7,8,12,13,14,15)/3 ↦ (13,14,15,16,17,18)/3 | 1 |
| spine: S.X5.mark | (0,3,4)/1 (1,4,5)/1 (3,5,6)/1 (0,6,7)/1 (0,7,8)/1 (0,7,8,9)/1 (0,9,10)/1 (7,10,11)/1 (9,11,12)/1 → 2 cuts → … (0,11,12)/1 (0,12,13)/1 (0,12,13,14)/1 (0,14,15)/1 (12,15,16)/1 | 2 |
| spine: S.XT.mark | census-3 start (1,3,4)/1 (1,2,4,5)/1 (1,3,4,5,6)/2, 3 cuts; last (12,13,15,16)/1 ↦ (12,17,19,20)/1 | 3 |

No candidate survived. Single-call counts (`one 3`, 4,639 calls):
* H.ls: 1,098;
* K.up.ms: M only;
* K.cut.eq: E only;
* X.eq: 0 and X.mark: 0 at the starts themselves, but 57 and 16 one-call M hits inside the
  depth-14 trees;
* X5.mark and XT.mark: no one-call hit anywhere in the bounds.

## 4. Diagnosis

1. **Base names drop.** M lowers critical names and lengthens rows, e.g. (2,3,4) ↦ (0,1,3,4).
   This kills any label that ignores base entries or compares lengths by ≤. Fix: compare base
   entries by equality.
2. **Pointer retargeting at equal shape.** E and M replace the last row by a row of the same
   shape whose pointer reaches further back. Examples: E gives (0,1,2,4,5,6) ↦ (0,1,2,3,5,6),
   and M gives (4,5,6) ↦ (3,5,6).
   * **PROVED** `ladder_M`, `ladder_labels`, `no_shape_certificate`: one valid M call keeps the
     word of row shapes literally. So no certificate that holds between patterns with equal
     shape words can work, and this covers every Higman candidate with shape labels.
   * The up-forest sees E through depth; the cut-forest sees M. Hence X.
3. **Copy invariance (the obstruction).**
   * The map `ap` is order-preserving on the copied interval [a,b] and fixes names below t[0].
     So the copy has the same shapes, the same pointer forests for every pointer into the
     block, and the same copy-interval trees.
   * On a **ladder** the trigger row t has a twin in [a,b]. A ladder is a frame with two rungs
     of t's shape, and M builds ladders itself. The copy of the twin then lands at the end of
     Q with at least t's context, and P embeds by frame ↦ frame, t ↦ copy of the twin.
   * EXECUTED: every M hit is a ladder: all 4 X.mark one-call hits, and all 3,678 / 3,402 M hits
     of K.hi.mark / K.up2.mark, have a row of t's exact shape in [a,b].
   * Each refinement (X → X5 → XT) only moves the first hit from 1 call to 2–4 calls: two Ms add
     a rung.
   * E does the same through its block copy. After M-normalization, the limit row is
     regenerated with identical shape and context (the compact 2 row), like α ↦ α[1] containing
     α's own pattern.
4. **Mismatch with Laver's braid argument.** There, every call strictly descends and the
   subword property is monotone. Here M is a rank-preserving *unfolding*: P and M(P) have the
   same rank, and M(P) contains more copies. A certificate must separate P from a longer
   descendant of equal rank. The only features that do so are the absolute positions destroyed
   by `ap`, i.e. which embedding image a row lies in. Comparisons that respect names are
   realization coverings, and by A-R993 those are not a WQO.

**CONJECTURE (dichotomy).** If ⊴ is invariant under the interval renaming `ap`, then there are
valid P →⁺ Q with P ⊴ Q. Order-preserving comparisons that respect names are not WQOs. So a
certificate needs a level function λ, with λ(copy) < λ(original), built into gap-type labels.
That is an ordinal notation for the calls: idea 5b, not 5a.

## 5. Verdict on idea 5a

Negative for the stated form:
* Higman, planar Kruskal and gap embeddings on literal patterns, their intersections, and the
  copy-term refinement all fail within 1–4 raw calls (EXECUTED).
* The spine-restricted and M-collapsed versions also fail (EXECUTED).
* Higman and unlabelled Kruskal were excluded in advance by calibration (PROVED-paper).

Kept:
* the Lean reduction `ranked_of_wqo_certificate`, ready for any future ⊴;
* the calibration o(⊴) > sup rank;
* the ladder lemma.

Next, if pursued: a gap embedding whose labels are levels λ that strictly drop under `ap`. It
must be tested first on the ladder pairs above (`i1_higman_ladder_probe.py`). That is
equivalent to building the notation of 5b.
