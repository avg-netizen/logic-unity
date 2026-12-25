#!/usr/bin/env python3
"""Old and new page texts of integrate-dot-2-walls (WALLS3).
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:integrate-dot-2-walls'
T = {}
SHORT = (f"`HardWallConverseN 3` stays open. Below T·E·ω the pure order R₃ is described: comparison of any two points and the full list of hard walls, from order 2 and the first proper ≤₃-pair alone "
  f"(T its target, E the least epsilon number above C; `R3_compare_through_epsilon_root_omega`, `WallEval.total` [Lean, by Dot, statements compared, {N}]). "
  f"The converse is left exactly for the walls whose place in the list is an epsilon number from E on (`converse_three_iff` [Lean, no second reader yet])")
T['roadmap'] = [
(RM, "`HardWallConverseN 3` stays open.",
     SHORT + "; what is known of the first one: OPEN-TARGETS, section 10."),
(RM, "(WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`)",
     f"(WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`; there is one now below T·E·ω, not up to `coreBoundN 3`, {N})"),
]
T['details'] = [
(RD, "`HardWallConverseN 3` stays open.",
     SHORT + "."),
(RD, "\n### 2a. Native E and I\n",
     f"""
*WALLS3, state of 25 December.* A hard wall is a point such that nothing at or below it is ≤₁ anything above it. The values of the patterns of order 3 are hard walls; the question (`HardWallConverseN 3`) is whether every hard wall below the core is one. Let T be the target of the first proper ≤₃-pair, E the least epsilon number above C, L = T·E, and number the hard walls below the core in increasing order.
- *Below L·ω* [Lean, by Dot, statements compared, {N}]: for 0 < a < E the point T·ω^a reaches in ≤₁ exactly up to T·ω^a + T + w(a), where w(a) is the wall number a; this end is the wall number C·ω^a (`boost_stage`, `boost_wall_actual_index`). So all walls with number below E are computed from those of order 2 and T (`WallEval.total`, `WallEval.sound`), all are values, and any two points below L·ω are compared by a finite reduction to order 2 and that one pair (`R3_compare_through_epsilon_root_omega`). These are statements on ordinals, not a program on notations.
- *The first new wall H*, number E: L is the least point that is ≤₁ H, L + H = H (`boost_first_roof_absorbs_root`), and there is no wall in [L, H). So the tower does not go on in the same way.
- *What is left.* For every n ≥ 2 a least hard wall that is no value has an epsilon number as its number (`least_missing_wall_index_epsilon`, by Dot). So `HardWallConverseN 3` holds if and only if the walls whose numbers are epsilon numbers from E on are values (`converse_three_iff` [Lean, no second reader yet]).
- *Next statement.* L·ω < H ≤ v, where v is the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_gt`, `first_roof_le_nested` [Lean, no second reader yet]). If no wall lies strictly between L·ω and v, then H = v is a value (`first_roof_eq_nested`), and the next case is the next epsilon number (`next_missing`). Conjecture: H = v = L·ω + L, as for ε₀ in order 2, where the wall is ε₀·ω + ε₀.
- *Size.* This is a small part: E is the next epsilon number after C, and the walls go on at least to κ₃. A proof needs a law for all epsilon numbers at once, not one more step.

### 2a. Native E and I
"""),
(RD, "(WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`)",
     f"(WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`; there is one now below T·E·ω, not up to `coreBoundN 3`, {N})"),
]
T['targets'] = [
(OT, "| 9. Track A | is every critical name a critical point? | 20, 28 |\n",
     "| 9. Track A | is every critical name a critical point? | 20, 28 |\n| 10. WALLS3 | is every hard wall of order 3 the value of a pattern? | – |\n"),
(OT, "A yes would not give one *construction* that produces all four families.",
     f"""A yes would not give one *construction* that produces all four families.

## 10. WALLS3

**Question.** Pure R₃ is the class of ordinals with three relations ≤₁, ≤₂, ≤₃ (Carlson's relations of elementarity, without addition). A finite pattern with these relations has a *value*, the least possible largest point of a copy. The *core* is the supremum of the values. A *hard wall* is a point H such that no point at or below H is ≤₁ a point above H. Every value is a hard wall. Is every hard wall below the core a value? Lean: `HardWallConverseN 3`. For orders 1 and 2 the answer is yes (`hardWallConverseN_one`, `hardWallConverseN_two`). Reopened by the user on 25 December.

**Notation.** T is the target of the first proper ≤₃-pair, C the order type of the values of order 2, E the least epsilon number above C, L = T·E. The hard walls below the core are numbered in increasing order; H₀ is the wall with number E.

| Part | State |
|---|---|
| below L·ω | settled: all hard walls are values, and any two points are compared by a finite reduction to order 2 and the first ≤₃-pair (`local_hardWallConverse_root_omega`, `R3_compare_through_epsilon_root_omega`, Dot, checked {N}) |
| walls whose number is no epsilon number | cannot be the least counterexample, for any order from 2 on (`least_missing_wall_index_epsilon`, Dot, checked {N}) |
| H₀, the first wall from L on | **first open case.** L·ω < H₀ ≤ v, where v is the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_gt`, `first_roof_le_nested`, our own). It is enough to show that no hard wall lies strictly between L·ω and v (`first_roof_eq_nested`, our own). Conjecture: H₀ = v = L·ω + L |
| walls with a larger epsilon number | open. Together with H₀ this is the whole question (`converse_three_iff`, our own) |

A yes for H₀ alone moves the first open case only to the next epsilon number.

**Read first.** {N}, sections 2 and 3; A-R1602 and A-R1611 for equivalent and sufficient forms; N:walls3-matrices, why the matrices of Bashicu do not describe the values.

**Unchecked or too strong.** "Finite arithmetic trace" in Dot's memos means a finite derivation on ordinals; it is no algorithm on notations. A program that compares patterns exists only for values below T·ω^ω (A-R2245 to 2251)."""),
]
LOGTEXT = f"""**integrate-dot-2-walls** (25 December 2026, Claude, Opus 5.6; component 3) [Lean]. Dot's 30 modules `DotWalls3Transfinite*` built, statements compared, filed. Below T·E·ω pure R₃ is described from order 2 and the first proper ≤₃-pair (T its target, E the least epsilon number above C); before, this was known below T·ω^ω. All hard walls there are values. For every n ≥ 2 a least hard wall that is no value has an epsilon number as index. Our own module `RoadWalls3FirstRoof` [no second reader yet]: `HardWallConverseN 3` holds iff the walls with epsilon indices from E on are values; the first of them lies above T·E·ω and at most at the value of a pattern with four points. `HardWallConverseN 3` stays open."""
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a; ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'--- {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
