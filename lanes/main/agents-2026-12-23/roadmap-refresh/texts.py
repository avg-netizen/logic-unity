#!/usr/bin/env python3
"""New texts for ROADMAP.md and ROADMAP-DETAILS.md (roadmap-refresh, 24 December 2026).
texts.py                  : checks every item, writes nothing
texts.py --apply [KEY...] : writes the pages. For the main thread only.
Two kinds: T (old text, exactly once -> new text) and L (the whole line that begins with a given text -> new line; the line must still be
the one I read: its hash is compared, so a change made in between shows up as BAD)."""
import sys, pathlib, hashlib
R = pathlib.Path(__file__).resolve().parents[4]
RM, RD = 'ROADMAP.md', 'ROADMAP-DETAILS.md'
h = lambda s: hashlib.sha256(s.encode()).hexdigest()[:10]
I = []
def T(key, f, old, new): I.append(('T', key, f, old, new, None))
def L(key, f, start, sha, new): I.append(('L', key, f, start, new, sha))

# ---------------------------------------------------------------- ROADMAP.md
T('date', RM, "State of 24 December 2026, 12:38 CST.", "State of 24 December 2026, 16:30 CST.")
T('stages', RM, "| CLOSURE (blocked rows 4–6); signed occurrence;", "| CLOSURE (blocked rows 4–6, 26); signed occurrence;")
T('stages', RM, "MIXED-MINIMA (row 11); RECOVER (row 12); for the weak-base result", "MIXED-MINIMA (rows 11, 30); RECOVER (rows 12, 24); for the weak-base result")
T('stages', RM, "strength bounds from both sides (from below there are five implications over RCA₀: if the canonical codes have no descending sequence, neither have the notations below ε₀ [Lean, second reader N:audit-combined-29; N:lower-eps], below Γ₀, and below φ(1,0,0,0) [Lean, second reader N:audit-combined-30; N:lower-phi]; and then neither PAT nor the usual Peano arithmetic derives a contradiction [Lean, `nd_pat_prv`, `nd_pa_prv`], nor the usual system with set variables, induction for all formulas, and comprehension for formulas without quantifiers over sets [Lean, `nd_u2_prv`, second reader N:read-gentzen-sets]);",
  "strength bounds from both sides (from below there are only implications over RCA₀: if the canonical codes have no descending sequence, neither have the notations below φ(1,0,0,0), and neither the usual Peano arithmetic nor its extension by set variables, with comprehension for formulas without quantifiers over sets, derives a contradiction; `nd_phi_prv`, `nd_pa_prv`, `nd_u2_prv` [Lean, second readers N:audit-combined-30, N:reader-1, N:read-gentzen-sets]);")
T('stages', RM, "A calculus that says something about the measure itself; blocked rows 21 and 22.", "A calculus that says something about the measure itself; blocked rows 21, 22, 29.")
T('stages', RM, "in both directions (row 20). Pure patterns", "in both directions (rows 20, 28). Pure patterns")

L('rank', RM, "| **RANK**: locate the supremum of the ranks.", '2316481ebc',
"| **RANK**: locate the supremum of the ranks. For components 4, 6, 8 | (W), whether tapes with short rows reach all large ranks: blocked rows 3, 31; the first open width is 5. An upper bound for R without displays that uses more than the computability of the calls, or one with a notation; it needs a new idea. | R ≠ H, and H + ε₀ ≤ U ≤ R [Lean, `RoadRankADiagonal`]. Under a normal measure or I3, R is at most a countable ordinal D [Lean, Details]. At width 5 the supremum is at least s·ω + ω, s the supremum for one sequence of tapes (`five_double`) [Lean, N:three-left, no second reader yet]. | such a bound; an upper bound meeting a lower-bound law would be the first exact rank calibration beyond C. For (W): Details. Not wanted: more attained ranks, one diagonal at a time |")
T('rank', RM, "(24 December, second reader N:read-open-targets).", "(24 December; second reader for the version of 14:17, N:read-open-targets).")
T('witnesses', RM, "| (F): blocked rows 2 and 8. |", "| (F): blocked rows 2, 8, 27. In the one family that is studied further, the first open case is n = 4d (OPEN-TARGETS, section 2). |")

L('cross-root', RM, "| **CROSS-ROOT**: names for valid tapes of rank below H", '72f95d0555',
"| **CROSS-ROOT**: names for valid tapes of rank below H, from the tape alone (`MainQuestion`). For components 3 to 6 | All valid tapes below H; the classes `OrdC`, `OrdA`, `OrdB`, `OrdE`. Blocked rows 1, 7, 9, 10, 13–19, 25, 32. | *Solved* on `NamedC tabS`, which contains `OrdK` (`names_named`), and on `NamedC tabTrans`: products and powers over blocks for all epsilon numbers below φ(ω,φ(ω,0)) (`names_tabTrans`, by Gemini) [Lean, second readers N:read-names, N:integrate-gemini-4]. *One question* for `OrdC`, `OrdA` and `OrdB` (`namesA_iff_namesC`, `namesB_iff_namesC`); a computable table of blocks from φ(ω,φ(ω,0)) on and below C would settle it (`namesC_of_phiOmTop_gap`, by Gemini, same reader). For `OrdE` certain epsilon steps on names are needed as well (`ordE_iff`). *`MainQuestion`* holds iff some program compares all valid tapes below H (`mainQuestion_iff_comparesOn`, by Gemini, second reader N:check-gemini-1), and iff one step at the limit tapes has a program (`mainQuestion_iff_limitStep`) [Lean; where no reader is named, none yet]. All classes and limits: `lanes/main/cross-root/STATE.md`; in short: OPEN-TARGETS, section 5. | the map with its correctness proof, or a reduction showing that no program compares all valid tapes of rank below H |")

L('recover', RM, "| **RECOVER**: which generated actions show the same patterns?", 'be40330808',
"| **RECOVER**: which generated actions show the same patterns? For component 2 and point 2 of the test | Two points from n = 6 on; three or more points. Blocked rows 12, 24. | On an action's own critical names all actions show the same patterns; on arbitrary points this fails for actions in general [Lean, with hypotheses, Details]. Any two movers of limit ranks agree on one point (`one_invariant`) [Lean, second reader N:read-4]. On two points they agree for patterns with one word and for patterns in which no word sends one point to the other; the rest is equivalent to equal finite tables for all n, true for n ≤ 5 (`two_recover_iff_from_six`) [Lean, by Gemini, second reader N:integrate-gemini-3]. | Details |")

L('measure-b', RM, "| **ONE MEASURE (b)**: a finite calculus for the iterates with addition", 'eef7f1d5b6',
"| **ONE MEASURE (b)**: a finite calculus for the iterates with addition, or with membership | Sums with two moving maps, and a level: blocked rows 21, 29. Other elements of the iterates: blocked row 22. No unblocked next step is known. More open points, also on names of measures: Details, \"3. One measure\". | *Addition:* see stage 3. *Sums with moving maps:* with three or more no program decides which patterns occur along ω (`compile3_iff_nat`, by Gemini, second reader N:integrate-gemini-2; the last steps by hand, with the MRDP theorem quoted); with one map a program does (by hand, N:measure-small-class, second reading by Gemini). *Membership* between arbitrary sets is too much: undecidable for some list of three bounded formulas (`undecidable`) [Lean, audit 32]. *Points with a fixed list of sets*, the earlier choice: no relation on the points beyond order. | which patterns occur, comparison and recovery, with least copies scored by decision 3 |")

L('free', RM, "**Free targets since 24 December**", '45be169700',
"""**Free targets of 24 December** (named need, not blocked; claim, settling condition and use: N:next-needs, N:next-needs-2, N:next-needs-3). Names, hypotheses and readers of what is done: Details, "Calibration", and `lanes/main/weak-base/EXPOSITION.md`.

| Target | State |
|---|---|
| 1. From the canonical codes down to notations | done: below ε₀, Γ₀ and φ(1,0,0,0) (`nd_eps_prv`, `nd_gam_prv`, `nd_phi_prv`) |
| 2. The same for a system of arithmetic | done over RCA₀: no descent of the codes excludes a contradiction in PAT, in the usual Peano arithmetic, and in its extension by set variables (`nd_pat_prv`, `nd_pa_prv`, `nd_u2_prv`) |
| 3. Comparison under iteration for Mixed | done on critical names, if each stage uses its own embeddings; whether that meets the requirement is for the user to judge (N:mixed-iteration) |
| 4. What decision 7 asks of Mixed | done as far as row 11: charts meet `Few` and not `Types`; a definition of closed sets is proposed for valid tapes, not for Mixed, and its representation theorem is open; whether its reason meets decision 7 is for the user to judge (N:mixed-closed; N:audit-closed, section 5) |
| 5. A second reader for A-R2442 to A-R2444 | done (N:witness-read) |
| 6. A finite form of the covering principle | done: true on ℕ, and over RCA₀ it excludes a contradiction in Peano arithmetic (`flmArSent_nat`, `flmAr_paAr_prv`); no bound for n |
| 7. The case of Kruskal's theorem behind the covering | done for all recognized tapes (`cov_nt_prv`); for the canonical codes alone the exact case is open, between `ntSent` and `swSent` (`covc_sw_between`, no second reader yet) |
| 8. The case behind the well-order of the canonical codes | open, claimed 24 December (`wo-kruskal`; N:next-needs-3, target 1): is `gfSent` enough, is it needed? |
| 9. The finite form at the strength of the system with set variables | open, free (N:next-needs-3, target 2) |

For least copies of Mixed the condition of decision 8 is met: an impasse, to be reported to the user; no alternative qualifies for a change of priority. Lines that end because no need is left in them: N:next-needs, section 3.""")

L('measure-a', RM, "- a short first level against a long second one, for κ < κ′", 'e94c79e7ed',
"- a short first level against a long second one, for κ < κ′. The iterate is a level of U′ if κ′ is regular and uncountable, the iterate is well-founded and some κ₀ < κ′ has a measure U₀ normal at κ₀⁺ of L[U₀] (`short_below`); other cases: Details. Open is exactly `ShortRest`: no such κ₀, no normal measure on all subsets of κ′, and the short level not in L[U′] [Lean, N:short-below, no second reader yet]. For κ = κ′ it can fail (`short_same_kappa`);")

T('closure', RM, "| **CLOSURE** on E and I. For components 3, 6, 9 | Open; blocked rows 4–6 (decision 1). | Details |",
  "| **CLOSURE** on E and I. For components 3, 6, 9 | Open; blocked rows 4–6, 26 (decision 1). On I an exact condition for S = K at a last cut, S a positive core (`posCore_lastCut_eq_iff_kept`, by Gemini, second reader N:integrate-gemini-3). On E it is enough that walls come arbitrarily close to S_E (`stageOne_eq_coreLimit_of_cofinal_walls`, second reader N:read-two-pins); they are known below ε₀·ω^ω (`GeminiClosureEWallTower`, second reader N:integrate-gemini-4) [Lean]. | Details |")
T('minima', RM, "| **MIXED-MINIMA**. For component 3 | Open; blocked row 11. | Details |",
  "| **MIXED-MINIMA**. For component 3 | Open; blocked rows 11, 30. The shortest Mixed tape has a least chart iff five statements on the tables hold; none is decided (`seed_criterion`) [Lean, N:seed-criterion, no second reader yet]. | Details |")
L('finite', RM, "| **FINITE PROOF**: a proof over RCA₀", '08f46121d7',
"| **FINITE PROOF**: a proof over RCA₀ that the canonical order of Mixed has no infinite descent, from KT(Σ), a case of Kruskal's theorem for terms. For components 5, 8, 10 | **Missing:** an independent reader (decision 9; all readers so far were sessions of one model); which case of Kruskal's theorem the canonical codes need (free targets 7, 8); the strength of KT(Σ), with one upper bound, Π¹₁-CA₀ (`pi1_kt`) [Lean, second reader N:kruskal-above-read]; a derivation that is written down. **Done:** RCA₀ derives that the canonical codes are linearly ordered and that KT(Σ) makes them a well-order (`rca_main`) [Lean, second reader N:audit-final], also over every base step whose number of rows is constant and not 0 (`kt_stp0WO_prv`) [Lean, by Gemini, second reader N:integrate-gemini-1]. The paper proof covers the whole chain [hand, three readings without a wrong step, `lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md`]. For the independent reader: a shorter text with instructions [hand, N:finite-paper; read once by a session of the same model, N:paper-read], and the list of definitions in N:audit-final, section 4. | met by `kt_cod_prv` and `lin_prv`; the paper proof still needs its independent reader (decision 9). No independence claim without a further reduction |")
T('later', RM, "| `Limit.Exact`, blocked row 20 |", "| `Limit.Exact`, blocked rows 20, 28 |")

L('blocked', RM, "`lanes/main/BLOCKED-OPUS56.md` has 32 rows", 'ee48bb6e68',
"`lanes/main/BLOCKED-OPUS56.md` has 32 rows (24 December). Read it before you take or give a target; add a row at every stop. A stop says nothing about the mathematics.")
L('blocked', RM, "Rows: RANK (W) 3;", '9cc7e353f6',
"""Rows: RANK (W) 3, 31; WITNESSES (F) 2, 8, 27; CLOSURE 4–6, 26; CROSS-ROOT 1, 7, 9, 10, 13–19, 25, 32; MIXED-MINIMA 11, 30; RECOVER 12, 24; Track A `Limit.Exact` 20, 28; one measure 21, 22, 29; base steps of Mixed tapes, whether the condition on the first row is needed, 23 (answered: no).
- *Closed for our Opus 5.6 agents:* the trials of 24 December on small parts were stopped on rows 1, 2, 3, 5, 8, 11, 12, 13, 20 and 21 (stops 24 to 32). Nothing further of these rows is taken up by them, except two trials on row 1 that the user allowed at 16:22 (`idle-rows`, `jump-on-names`).
- *Open for everybody else:* other models and people may take every open part of every row. Where to start: `lanes/main/agents-2026-12-23/handover/HANDOVER.md` and the last column of the list.""")

# ---------------------------------------------------------------- ROADMAP-DETAILS.md
T('d-head', RD, "State of 23 December 2026, 14:13 CST, for the parts without a later date; the parts on moving maps, named maps, RCA₀ and the finite proof go to 24 December, 07:00 CST. Through A-R2459 the notes are committed; A-R2440–2459 (WITNESSES, CLOSURE on E; commits `4424105`, `f3712a3`) are not audited, and quoted as such.",
  "State of 24 December 2026, 16:30 CST; a part with its own date has the state of that date. Of A-R2440–2459 (WITNESSES, CLOSURE on E; commits `4424105`, `f3712a3`) only the definitions of A-R2442–2444 have a second reader (N:witness-read).")
T('d-head', RD, "the user's decisions of 23 December stand near the end. Current holders", "the user's decisions of 23 December stand in `ROADMAP.md`. Current holders")
T('d-head', RD, " The user's decisions are collected near the end, with what is still to be asked.", " What is still to be asked of the user stands in `ROADMAP.md`.")
T('d-stages', RD, "a structural WQO on the terms that the parser reads, not on the rows; a canonical", "a structural WQO on the terms that the parser reads, and one on the rows (next paragraph); a canonical")
T('d-stages', RD, "they run on `NamedC tabS`, so on `OrdK` (`names_named`, `names_ordK`; see CROSS-ROOT).", "they run on `NamedC tabS`, so on `OrdK`, and on `NamedC tabTrans` (see CROSS-ROOT).")
T('d-rank', RD, "Neither (W) nor an upper bound follows.", "Neither (W) nor an upper bound follows. 24 December: `narrowSup 5` is at least s·ω + ω, s the supremum of the ranks of one sequence of tapes (`five_double`, `RoadRankThreeLeftDouble` [Lean], N:three-left, no second reader yet); a further tape of this family is blocked row 31.")
T('d-recover', RD, " One later attempt was paused, nothing proved (`lanes/main/agents-2026-12-23/recover-pair/NOTE.md`).", "")
T('d-cross', RD, "**Open.** Solved for the tapes of the class `NamedC tabS`, which contains `OrdK` (`names_named`, `names_ordK`, second reader N:read-names); this program gives no wrong name on any tape (`names_right`). Membership in `OrdK`, `OrdC`, `OrdW`, `OrdA` has a test that halts on every valid tape with a rank (`ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`).",
  "**Open.** Solved for the tapes of the class `NamedC tabS`, which contains `OrdK` (`names_named`, `names_ordK`, second reader N:read-names); this program gives no wrong name on any tape (`names_right`). Solved also for `NamedC tabTrans`, with products and powers over blocks for all epsilon numbers below φ(ω,φ(ω,0)) (`names_tabTrans`, by Gemini, second reader N:integrate-gemini-4). Membership in `OrdK`, `OrdC`, `OrdW`, `OrdA`, `OrdB`, `OrdE` has a test that halts on every valid tape with a rank (`ordK_test` and so on). The whole question is equivalent to one step at the limit tapes (`mainQuestion_iff_limitStep`, N:from-calls-only, no second reader yet).")
T('d-closure', RD, "Little touched: a last cut with S a positive core; there a failure gives", "At a last cut with S a positive core a failure gives")
T('d-closure', RD, "and all walls below (ε₀·ω+3)·ω are known; they are cofinal there.", "and all walls below ε₀·ω^ω are known; they are cofinal there, and from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is none (from (ε₀·ω+3)·ω on by Gemini, `GeminiClosureEWallTower` and two modules before it, second readers N:integrate-gemini-1, -2, -4).")
T('d-track', RD, "the text read in audit C2, its corrections being applied)", "the text read in audit C2 and corrected)")
# Three generations of the same theorem (first row (3,…) and no row (0,·,·,3,…); first row (3,…); any rows) become one; the names stand in weak-base/EXPOSITION.md
L('d-base', RD, "**For every base step, 24 December**", '5966f2ed8d',
"**For every base step, 24 December** [Lean, by Gemini, `GeminiWeakBaseAnyStepCover`, second reader N:integrate-gemini-1]: let T(j) be any rows whose number is ≥ 1 and the same for all places j. In every model of RCA₀ two legal sources have the same tape over T iff their values are equivalent (`AnyStep.unique_reading`), the canonical tapes over T are a set and a linear order (`tp_set`, `tp_Lin`), with KT(Σ) a well-order (`tp_WO`), and order and covering do not depend on T (`change`, `Cvb.cvr_change`). With T as a set variable these and the statements on covering are nine sentences that RCA₀ derives, the well-order and the good pairs from KT(Σ) (`stp0Uni_prv`, `kt_stp0WO_prv`, `kt_stp0Good_prv` and six more). Not treated: a number of rows that changes with the place.")
L('d-base', RD, "- *In Lean*, in every model of RCA₀, for steps that also have no row (0,·,·,3,…)", '78c2c2cfc9',
"- *Our own proofs before,* for a first row (3,…), as every `Segment T` of the library has it: on paper `lanes/main/agents-2026-12-23/any-base/PROOF.md` [hand, second reader N:audit-combined-16]; in Lean `RoadWeakBaseBas*`, `RoadWeakBaseBat*` (`kt_stpWO_prv`; second readers N:audit-combined-16, N:audit-combined-20) and, for covering, `RoadWeakBaseCvb*` (N:cover-bases, second reader N:audit-combined-27).")
L('d-base', RD, "- *Without that condition:* the modules `RoadWeakBaseBat*`", 'e2b91de110', None)
L('d-base', RD, "- *As a set:* the canonical tapes over T are a set of the model", '8a19e26a98', None)
L('d-base', RD, "- *With T as a set variable* these are single sentences", 'b23e443045', None)
L('d-base', RD, "- *On ℕ* each `Segment T` of the library gives such a step", 'f78490d537',
"- *On ℕ* each `Segment T` of the library gives such a step, with the tapes `emitTape (T 5) p` (`Bat.Lib.prt_stB`, `Bat.Lib.seg_can`) [Lean, second reader N:audit-combined-20; N:any-base-2]; more generally `emitTape B` for every B ≠ [] (`emit_can0`) [Lean, by Gemini, as above].")
L('d-base', RD, "- *The condition \"the first row begins with 3\" is not needed.*", '781b5a9f45', None)

if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; keys = [x for x in a if not x.startswith('--')]
    S, bad, n = {}, 0, 0
    for kind, key, f, old, new, sha in I:
        if keys and key not in keys: continue
        if f not in S: S[f] = (R/f).read_text()
        t = S[f]; n += 1
        if kind == 'T':
            ok = t.count(old) == 1
            if ok: S[f] = t.replace(old, new)
            why = f'{t.count(old)} times'
        else:
            ls = t.split('\n'); c = [i for i, l in enumerate(ls) if l.startswith(old)]
            ok = len(c) == 1 and h(ls[c[0]]) == sha
            why = f'{len(c)} lines' + (', changed since I read it: ' + h(ls[c[0]]) if len(c) == 1 else '')
            if ok:
                if new is None: del ls[c[0]]
                else: ls[c[0]] = new
                S[f] = '\n'.join(ls)
        if not ok: bad += 1; print('BAD', key, f, repr(old[:70]), why)
    for f, t in S.items():
        o = (R/f).read_text(); print(f, len(o.split()), '->', len(t.split()), 'words')
        out = R/'lanes/main/agents-2026-12-23/roadmap-refresh/scratch'/(pathlib.Path(f).name)
        if '--out' in a: out.parent.mkdir(exist_ok=True); out.write_text(t)
        if ap and not bad: (R/f).write_text(t); print('written', f)
    print(n, 'items,', bad, 'bad'); sys.exit(bad > 0)
