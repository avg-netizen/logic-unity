"""Proposed texts (patterns-text). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
OLD='for N = 2 and N = 3 some pattern has a value that no standard matrix has (`gap_two`, `gap_three` [Lean], N:walls3-matrices).'
T=[
('ROADMAP.md', OLD,
 OLD+' Over all N the patterns reach the whole of Hunter\'s set (`type_all_le` [Lean, no second reader yet; N:std-hunter]). For N = 2 their length is exactly C [Lean, A-R1819]. By citation, not in our Lean: for N ≥ 2 their length is at least the ordinal of Π¹_{N−1}-CA₀, and the supremum over N at least that of second-order arithmetic (the four steps: N:patterns-text). No upper bound is known for N ≥ 3.'),
('ROADMAP-DETAILS.md', OLD,
 OLD+''' Over all N the patterns reach the whole of Hunter's set: its order type is at most the supremum of `canonicalAnswer N` (`type_all_le` [Lean, no second reader yet; N:std-hunter]). Expansion ends for all matrices, standard or not, and all choices of n in A[n] (`lt_wf` [Lean, no second reader yet; N:matrix-lower]).

*Sizes, by citation.* Let κ_N be `canonicalAnswer N`, the order type of the values of the patterns of order N. Then κ_N ≥ |Π¹_{N−1}-CA₀| for N ≥ 1 (ACA₀ for N = 1), in four steps. (1) κ_N ≥ the type of the standard matrices with N rows (`type_std_le` [Lean]). (2) These are the matrices of the outside project: in our Lean up to Hunter's set (`type_hun`), then by reading the two definitions. (3) Their type is `pto (N−1)`: outside Lean, `BMSBounds.pto_eq_rowLimit` (hzyhhzy, commit `dc3aa065`), built and replayed here, proof not read. (4) `pto (N−1)` is the usual ordinal: Kreisel's theorem, from the literature. In the same way sup κ_N ≥ |Z₂|, with `type_all_le` and `Z2BM4.z2_eq_bm4` (Goucher, commit `9bd7bb00`). Steps 2 to 4 are not in our Lean [N:std-hunter, section 3].

*N = 2.* κ₂ is A of the Notation, so κ₂ = C = W = O [Lean, A-R1816, 1819]. W is Wilken's 1^∞, which he identifies with the ordinal of KPℓ₀ and Π¹₁-CA₀ [source]. With steps 2 to 4 the two-row matrices have the same order type, although some value is missed (`gap_two`). For N ≥ 3 no upper bound is known.'''),
('lanes/main/track-a/EXPOSITION.md',
 'A pattern with a chosen point names an ordinal below C, and each such ordinal has a name; two names are equal if they name the same ordinal.\n',
 '''A pattern with a chosen point names an ordinal below C, and each such ordinal has a name; two names are equal if they name the same ordinal.

**Length, also for more relations.** Patterns of order N have N relations ≤₁, …, ≤_N. The *value* of a pattern is the smallest possible greatest point of an increasing map into the ordinals that preserves these relations. Let κ_N be the order type of all values. For N = 2 it is C [`HeightWilkenTrace.A_eq_C`]. For every N it is at least the order type of the standard Bashicu matrices with N rows, a notation system of finite tables of numbers [`PatMat.type_std_le`]. The matrices do not describe the patterns: for N = 2 and N = 3 some pattern has a value that no such matrix has [`PatMat.gap_two`, `PatMat.gap_three`]. By results of others, which we have not checked in full, κ_N is at least the ordinal of Π¹_{N−1}-comprehension. A text on this: `lanes/main/agents-2026-12-23/patterns-text/TEXT.md`.
'''),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 'ACA₀ with induction for all formulas derives none of the three (`pat_not`).\n',
 '''ACA₀ with induction for all formulas derives none of the three (`pat_not`).

   *Patterns of order N and Bashicu matrices* [Lean, no second reader yet; N:matrix-lower, N:std-hunter, N:walls3-matrices]. Bashicu matrices are finite tables of numbers with a rule of expansion. The patterns of order N, ordered by their values, are at least as long as the standard matrices with N rows (`type_std_le`). Over all N they are at least as long as all standard matrices together (`type_all_le`). Expansion ends for every matrix, standard or not (`lt_wf`). But the matrices do not describe the patterns: for N = 2 and N = 3 some pattern has a value that no standard matrix has (`gap_two`, `gap_three`).

   *Sizes, by citation.* With a Lean result of others that we built but did not read (hzyhhzy), a comparison of definitions and Kreisel's theorem, the length for order N is at least the ordinal of Π¹_{N−1}-CA₀. Over all N it is at least that of second-order arithmetic. For N = 2 the length is exactly that of Π¹₁-CA₀: our Lean gives C, and Wilken identifies this ordinal. For N ≥ 3 no upper bound is known. A text for a logician outside the project: [`patterns-text/TEXT.md`](../patterns-text/TEXT.md); nothing was sent.
'''),
]
LOGTEXT='**patterns-text** (25 December 2026, Claude, Opus 5.6) [text and citation; one small Lean check]. A text for a logician outside the project on the patterns of order N and the Bashicu matrices (N:patterns-text, `TEXT.md`; not sent). The citation κ_N ≥ |Π¹_{N−1}-CA₀| is given in four steps. For N = 2 the paper of Carlson and Wilken (2012) was opened: Corollary 7.14 speaks of our patterns (pure, no closure condition; R₂ in place of R_ω, with the same values) and gives κ₂ ≤ 1^∞. The equality was already in our Lean: κ₂ = A = C = W = O (A-R1816, 1819), put together with `type_std_le 2` in `scratch/PtTwo.lean`. So by citation κ₂ is |Π¹₁-CA₀|, as Carlson conjectured, and also the type of the two-row matrices. In print we found no lower bound for N ≥ 3; the search was short. Noted for an expert: with the citation for N = 3, a claim of Wilken on patterns of order 2 with addition and a conjecture of Carlson on how addition and one more relation compare do not seem to fit together.'
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
