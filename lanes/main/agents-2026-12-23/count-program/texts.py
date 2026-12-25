#!/usr/bin/env python3
"""Old and new page texts of count-program.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
A = 'lanes/main/agents-2026-12-23/'
TX, RD = A + 'additive-text/TEXT.md', 'ROADMAP-DETAILS.md'
N = 'N:count-program'
T = {}
T['count-two'] = [
(A + 'count-two/NOTE.md', "That the theory sees this isomorphism is not counted; see section 4 there.)",
     "That T proves these computable orders to be well-ordered is counted in `../count-program/NOTE.md`: their points map directly into the model of section 3, in ACA₀. The isomorphism is not needed.)"),
]
T['proof'] = [
(TX, "*Proof of Theorem B3.* Fix k, and the recursive fair list e of section 4. By 6.1, L_k is recursively enumerable with a decidable order. Numbered in the order of enumeration, it is a recursive linear order "
     "on ℕ or on a finite set, and C_k^∞ is recursive in it. T₂ proves of the index of this order that it gives the points of C(C_k/∅). It proves that this structure is well-ordered, by 6.2 to 6.4, for every "
     "list e. By (a), T₂ proves that C_k^∞ is well-ordered, also with one more point on top. So its type is less than |T₂|. ∎",
     """*Proof of Theorem B3.* Fix k. Let R_k be the relation R(k, ·, ·) of 4.1, for the order C_k^∞ that the program `prog` generates. It is given by an index.

1. *The program in T₂.* The stages D₀, D₁, … of the program are finite objects, and n ↦ D_n is primitive recursive. T₂ proves that R_k is the lexicographic order of the sums over the points of all D_n, that each D_{n+1} is D_n or an allowed insertion in it, and that the laws hold at each stage. These are inductions on n for statements that begin with one universal number quantifier.
2. *The model.* By 6.2 to 6.4, T₂ proves that there is a model S that contains a chain of k points for ⊏₂ (5.5). S is well-ordered, the laws hold in it and its relations reflect.
3. *The map.* The chain D₀ maps into S. By the extension lemma (4.2, step 3) this map extends to all D_n. Here ACA₀ is enough: a map from a stage into S is a finite object; "each map of stage m extends to stage n, with the points put below a above any given finite set" is arithmetical in S and is shown by induction on n; and taking the least code of an extension in each step gives the sequence of maps by primitive recursion in a set that is arithmetical in S. Let f be the union.
4. *The end.* f is increasing, so it takes sums over the points of the D_n to sums over S, in an increasing way. By (a) these are well-ordered. So T₂ proves that R_k has no descending sequence, also with one more point on top, and the type of C_k^∞ is less than |T₂|. ∎

T₂ need not prove that every allowed insertion is carried out, or that relations reflect in L_k. Steps 3 and 4, as mathematics, are in Lean in this form (`CoreTwo.points_wf`). For the structure C(C_k/∅) of section 5, with any list e, the argument is the same by Lemma 1."""),
(TX, "| B1 | `RoadCoreTwoPlain` (stages, the three rules, C_k^∞, the program, computability), with sections 1 and 3 of `RoadOrderThreePlain` and `HasType` of `RoadStrengthPlain` | `CoreTwo.coreTwo`. ",
     "| B1 | `RoadCoreTwoPlain` (stages, the three rules, C_k^∞, the program, computability), with sections 1 and 3 of `RoadOrderThreePlain` and `HasType` of `RoadStrengthPlain` | `CoreTwo.coreTwo`; for the count in 6.5 `points_wf`. "),
]
T['details'] = [
(RD, "by hand remains only that Π¹₂-CA₀ proves each single one of them to be well-ordered, one β₂-model for each point (N:count-two);",
     "by hand remains only that Π¹₂-CA₀ proves each single one of them to be well-ordered, one β₂-model for each point (N:count-two; for the computable orders of the program themselves N:count-program);"),
]
T['notes'] = [
(A + 'additive-text/NOTE.md', "| by hand, with the citation on β₂-models | `../count-two` |", "| by hand, with the citation on β₂-models | `../count-two`; for the order of the program `../count-program` |"),
]
LOGTEXT = f"""**count-program** (25 December 2026, Claude, Opus 5.6; lane C). A gap in the bound Core(R₂⁺) ≤ |Π¹₂-CA₀| is closed. The count (N:count-two) showed that Π¹₂-CA₀ proves lane B's form of the generated order for C_k to be well-ordered; the order that is proved computable (`CoreTwo.Recursive`) comes from the program `prog`, and that the theory sees the two to be isomorphic had not been counted. The isomorphism is not needed: the program's points map directly into the well-ordered model with a chain of k points that the k steps of the count provide (`cov_into`, `steps_wf`, `points_wf` in `RoadCoreTwoPlainCount` [Lean, no hypotheses, no second reader; official build passed]). This passage needs only ACA₀: Π⁰₁ and arithmetical inductions, recursions with numbers as values, least numbers as choices [hand, table in the note]. So for each single k Π¹₂-CA₀ proves the computable order `Rk k` to be a well-order, given the count of the k steps and the theorem on β₂-models. Rows 33 and 35 to 38 not touched; no safeguard stop. Note: {N}."""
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
