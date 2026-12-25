#!/usr/bin/env python3
"""Old and new page texts of separation-lean.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
T = {}
DONE = []  # entered by the main thread
WB, LG = 'lanes/main/weak-base/EXPOSITION.md', 'lanes/main/cross-root/LOG.md'
KT = 'lanes/main/agents-2026-12-23/kruskal-text/TEXT.md'
# The separation has no hypothesis any more (Lean: RoadWeakBaseSepGSep; SepG.next_not, SepG.sep, SepG.sep_kt).
# Item 1: the text for outsiders.
T['1'] = [
(KT, "1. **The separation in section 2 rests on two quoted theorems.** That the first of them applies here is an argument by hand.\n2. **No person", "1. **No person"),
(KT, "\n3. **The exact strength of the finite statement is not proved.**", "\n2. **The exact strength of the finite statement is not proved.**"),
(KT, "\n4. The order type of the first system is proved", "\n3. The order type of the first system is proved"),
(KT, "\n5. The names φ(1,0,1,0) and φ(1,1,1,0) are not in Lean.", "\n4. The names φ(1,0,1,0) and φ(1,1,1,0) are not in Lean."),
(KT, "\n6. Several original papers were not opened", "\n5. Several original papers were not opened"),
(KT, "**The two cases are different: ACA₀ does not derive (K₁) ⟹ (K₂)** [Lean + source + hand]. Let E be",
     "**The two cases are different: ACA₀ does not derive (K₁) ⟹ (K₂)** [Lean]. No theorem is quoted for this. Let E be"),
(KT, "and one further ε-number K above them. Let E₀ be the part of E without K.\n",
     "and one further ε-number K above them. Let E₀ be the part of E without K. (In Lean the tables stand in place of the expressions of N₁.)\n"),
(KT, """- By J. Walsh, "Reflection ranks via infinitary derivations" (arXiv 2107.03521), Theorem 3.1, ACA₀ + "E is a well-order" proves the consistency of ACA₀ + "E₀ is a well-order" [source; the works cited in its proof were not opened]. His conditions on the order are not met word for word; an isomorphic copy meets them [hand].
- ACA₀ + "E₀ is a well-order" is consistent, since it is true [Lean]. By Gödel's second theorem [memory; for this system not in Lean] it does not prove its own consistency.
""", """- Let P be Peano arithmetic with transfinite induction along E₀ for all its formulas. Each sentence without set variables that ACA₀ + "E₀ is a well-order" derives is derivable in P [Lean].
- Let P* be the coded sequent calculus PAT with a rule for transfinite induction along E₀. RCA₀ derives: if E is a well-order, then P* has no derivation of the empty sequent [Lean]. This is Gentzen's reduction, with notations in E: a derivation of the empty sequent would give a descending sequence in E.
- By Gödel's second theorem, with all its conditions proved in Lean for P and P*, P does not derive that P* has no derivation of the empty sequent [Lean]. So ACA₀ + "E₀ is a well-order" does not derive "E is a well-order".

This says nothing about ACA₀ with induction for all formulas: whether that system derives (K₁) ⟹ (K₂) is not shown here. The argument with E does not carry over, since there "E is a well-order" follows from "E₀ is a well-order" [hand].

A theorem of J. Walsh, "Reflection ranks via infinitary derivations" (arXiv 2107.03521), Theorem 3.1, gives the same separation, together with Gödel's second theorem for ACA₀ + "E₀ is a well-order" [source; that it applies to an isomorphic copy of E: hand]. The proof in Lean does not use it.
"""),
(KT, """| ACA₀ does not derive (K₁) ⟹ (K₂), *if* ACA₀ + "E₀ is a well-order" does not derive "E is a well-order" | `Uni.sep_of` | no |
| ACA₀ + "E₀ is a well-order" is consistent | `Uni.nzer_consistent` | no |
""", """| ACA₀ does not derive (K₁) ⟹ (K₂) | `SepG.sep` | no |
| ACA₀ + "E₀ is a well-order" does not derive "E is a well-order" | `SepG.next_not` | no |
| RCA₀: E is a well-order ⟹ P* has no derivation of the empty sequent; P does not derive this conclusion | `Sep.con_of_next`, `SepG.tlx_con` | no |
"""),
(KT, "and `Uni.nzer_consistent` (the consistency used in the separation) on one such module", "and `SepG.sep` (the separation) on one such module"),
(KT, "the name φ(1,0,1,0); that Walsh's theorem applies. **Quoted:** Walsh's theorem; Gödel's second theorem for ACA₀ + \"E₀ is a well-order\"; everything under \"What was known\". No other statement in the table depends on a quoted theorem.",
     "the name φ(1,0,1,0); that Walsh's theorem gives the separation too. **Quoted:** everything under \"What was known\", and Walsh's theorem. No statement in the table depends on a quoted theorem."),
(KT, "- **The separation is not a theorem of Lean.** In Lean it has the hypothesis stated in the table.\n",
     "- **The separation is for ACA₀** and the systems it contains, not for ACA₀ with induction for all formulas.\n"),
]
# Item 2: the page on the weak base.
T['2'] = [
(WB, "Even ACA₀ does not derive W ⟹ C. This rests on two quoted theorems; the steps, each with its grade:",
     "Even ACA₀ does not derive W ⟹ C [Lean: `SepG.sep` in `RoadWeakBaseSepGSep.lean`]. No theorem is quoted for this. The steps, all in Lean:"),
(WB, "would derive \"N is a well-order\" [Lean: `next_of_arrow`, `sep_of`].", "would derive \"N is a well-order\" [Lean: `next_of_arrow`, `sep_of`]."),
(WB, """  3. ACA₀ with "N is a well-order" proves that ACA₀ with "N₀ is a well-order" is consistent *(source: J. Walsh, "Reflection ranks via infinitary derivations", arXiv 2107.03521, Theorem 3.1)*. That the theorem applies to these two orders is shown by hand.
  4. ACA₀ with "N₀ is a well-order" is consistent, since it holds in the usual numbers [Lean: `nzer_consistent`]. So by Gödel's second theorem *(standard)* it does not prove its own consistency, and with 3 it does not derive "N is a well-order".

  The same holds with Kruskal's theorem for the terms over c, g, f in place of W, and with KT(Σ) in place of C, since KT(Σ) implies C. Theorems of this point: `RoadWeakBaseNextEpsNot.lean`, `RoadWeakBaseNextEpsMap.lean`, `RoadWeakBaseNextEpsSen.lean`; no second reader yet.
""", """  3. Let P* be PAT, the coded Peano arithmetic of section 2, with a rule for transfinite induction along N₀ for all its formulas. RCA₀ derives: if no sequence in N descends, then P* has no derivation of the empty sequent. This is Gentzen's reduction with notations in N [Lean: `Sep.con_of_next`].
  4. What ACA₀ with "N₀ is a well-order" derives without variables for sets, Peano arithmetic with transfinite induction along N₀ derives too [Lean: `SepG.cons_tl`]. By Gödel's second theorem, proved in Lean for this system, it does not derive the conclusion of 3 [Lean: `SepG.tlx_con`]. So ACA₀ with "N₀ is a well-order" does not derive "N is a well-order" [Lean: `SepG.next_not`].

  In all, ACA₀ derives none of the implications from W, from "the canonical tapes are a well-order" or from Kruskal's theorem for the terms over c, g, f to C, to Kruskal's theorem for the terms with one more symbol with two places (with or without exchange of these), to the case of the previous point that belongs to all recognized tapes [`SepG.sep`], or to KT(Σ) [`SepG.sep_kt`]. *Not shown:* the same for ACA₀ with induction for all formulas. The steps above do not carry over: there "N is a well-order" follows from "N₀ is a well-order" *(hand)*. Another way to step 4, with quoted theorems: J. Walsh, "Reflection ranks via infinitary derivations", arXiv 2107.03521, Theorem 3.1 *(source; that it applies: hand)*, and Gödel's second theorem for ACA₀ with "N₀ is a well-order". Modules: `RoadWeakBaseNextEpsNot.lean`, `RoadWeakBaseNextEpsMap.lean`, `RoadWeakBaseNextEpsSen.lean`, `RoadWeakBaseSep*.lean`; no second reader yet.
"""),
(WB, "The last point is a further case, with two quoted theorems.", "The last point is a further case; it uses this theorem for Peano arithmetic with transfinite induction."),
]
# Item 3: the two roadmap pages.
T['3'] = [
(RM, "ACA₀ does not derive gfSent ⟹ swSent [Lean, from one hypothesis: `sep_of`; the hypothesis by a theorem of Walsh and Gödel's second theorem, quoted; no second reader yet; N:next-epsilon]",
     "ACA₀ does not derive gfSent ⟹ swSent, nor gfSent ⟹ KT(Σ) (`SepG.sep`, `SepG.sep_kt`) [Lean, no hypothesis left; no second reader yet; N:next-epsilon, N:separation-lean; before, from a theorem of Walsh and Gödel's second theorem, quoted]; for ACA₀ with induction for all formulas not shown"),
(RD, "ACA₀ does not derive the converse gfSent ⟹ swSent, nor from gfSent the covering, if ACA₀ with \"N₀ is a well-order\" does not derive \"N is a well-order\" (`sep_of`) [Lean]; this follows from a theorem of Walsh and Gödel's second theorem [quoted; that it applies: by hand; no second reader yet; N:next-epsilon].",
     "ACA₀ does not derive the converse gfSent ⟹ swSent, nor from gfSent or ndSent any of swSent, foSent, covcSent, ntSent, KT(Σ) (`SepG.sep`, `SepG.sep_kt`), since ACA₀ with \"N₀ is a well-order\" does not derive \"N is a well-order\" (`SepG.next_not`) [Lean; no second reader yet; N:next-epsilon, N:separation-lean]. The last statement follows also from a theorem of Walsh and Gödel's second theorem [quoted; that it applies: by hand]. For ACA₀ with induction for all formulas the separation is not shown."),
]
LOGTEXT = """
**separation-lean, separation-godel** (24 December 2026, Claude Opus 5.6, two subagents) [Lean, no second reader yet; N:separation-lean]. ACA₀ derives none of the implications from `gfSent`, `ndSent`, `codSent` to `swSent`, `foSent`, `covcSent`, `ntSent` (`SepG.sep`), nor to KT(Σ) (`SepG.sep_kt`). Before, `sep_of` had a hypothesis, which rested on a theorem of Walsh and on Gödel's second theorem, both quoted. Now: in every model of RCA₀, if no sequence in N descends, then PAT with a rule for transfinite induction along N₀ has no derivation of the empty sequent (`Sep.con_of_next`, Gentzen's reduction with notations in N), and Gödel's second theorem is proved for Peano arithmetic with this induction (`SepG.tlx_con`). Not shown for ACA₀ with induction for all formulas. The hypothesis of `msep_of` is not touched by this.
"""  # to be added at the end of lanes/main/cross-root/LOG.md
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
