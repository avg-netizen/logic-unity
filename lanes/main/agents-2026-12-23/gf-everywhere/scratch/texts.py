# Old/new texts: checks that each old text occurs once in its file, and writes them into NOTE.md at the line TEXTS.
R='/home/other/storage/projects/palace2/projects/logic-unity/'
W,M,P,D='lanes/main/weak-base/EXPOSITION.md','lanes/main/mixed/EXPOSITION.md','ROADMAP.md','ROADMAP-DETAILS.md'
T=[
(W,"- Whether the answer for Mixed needs its hypothesis KT(Σ), a statement about trees.",
"- Whether the answer for Mixed needs its hypothesis, a case of Kruskal's theorem for finite trees. The smallest case known to be enough has one constant and symbols with one and three places (section 2)."),
(W,"if KT(Σ) holds, the canonical tapes, which are the standard forms of the language, are well-ordered.",
"if KT(Σ) holds, the canonical tapes, which are the standard forms of the language, are well-ordered. A smaller case is enough: that for one constant and symbols with one and three places."),
(W,"| yes, `Uni.kt_cod_prv` | `audit-finite-2`, `audit-final` |",
"| yes, `Uni.kt_cod_prv` | `audit-finite-2`, `audit-final` |\n| **So does Kruskal's theorem for the terms over one constant c, g (one place) and f (three places), a case that KT(Σ) implies** | `Uni.no_descent_of_gf` | yes, `Uni.gf_cod_prv`, `Uni.kt_gf_prv` | no second reader yet |"),
(W,"| `Bat.tp_WO` | yes, `Uni.kt_stpWO_prv` | `audit-combined-20` |",
"| `Bat.tp_WO` | yes, `Uni.kt_stpWO_prv` | `audit-combined-20` |\n| The smaller case (c, g, f) is enough for every base; and the well-order over every base is equivalent to: no sequence of canonical tapes over ε descends | `Uni.tp_WO_of_nd`, `Uni.nd_of_tp_WO` | yes, `Uni.gf_stp0WO_prv`, `Uni.nd_stp0WO_prv` | no second reader yet |"),
(W,"[`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`].",
"[`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]. So it derives the smaller case too [`pi1_gf` in `RoadWeakBaseGfSen.lean`]."),
(W,"| yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |",
"| yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |\n| Both follow from Kruskal's theorem for the terms over one constant and symbols with one and three places | | yes, `Uni.gf_pa_prv`, `Uni.gf_u2_prv` in `RoadWeakBaseGfSen.lean` | no second reader yet |"),
(W,"it is not claimed that KT(Σ) is needed for the well-order of the canonical tapes,",
"it is not claimed that KT(Σ) or the smaller case is needed for the well-order of the canonical tapes, that the smaller case is weaker over RCA₀,"),
(W,"a short text for an outside reader in `lanes/main/agents-2026-12-23/finite-paper/PROOF.md`, not read by an outside reader yet;",
"a short text for an outside reader in `lanes/main/agents-2026-12-23/finite-paper/PROOF.md`, with the smaller case (c, g, f) as the hypothesis, not read by an outside reader yet;"),
(M,"no infinite sequence of them descends [`rca_main`].",
"no infinite sequence of them descends [`rca_main`]. For the second part a smaller case is enough, that for the terms over one constant and symbols with one and three places [`gf_cod_prv` in `RoadWeakBaseWoKruskalSen.lean`; no second reader yet]."),
(M,"The second one is not needed [`AnyStep.unique_reading`, `Uni.kt_stp0WO_prv`, by Gemini, read by `integrate-gemini-1`].",
"The second one is not needed [`AnyStep.unique_reading`, `Uni.kt_stp0WO_prv`, by Gemini, read by `integrate-gemini-1`]. Here too the smaller case is enough; and the well-order over every base is equivalent over RCA₀ to: no sequence of canonical tapes over ε descends [`gf_stp0WO_prv`, `nd_stp0WO_prv` in `RoadWeakBaseGfSen.lean`; no second reader yet]."),
(M,"It gives \"KT(Σ) is enough for the well-ordering of τ\".",
"It gives \"KT(Σ), and already the case for one constant and symbols with one and three places, is enough for the well-ordering of τ\"."),
(P,"(`kt_stp0WO_prv`) [Lean, by Gemini, second reader N:integrate-gemini-1].",
"(`kt_stp0WO_prv`) [Lean, by Gemini, second reader N:integrate-gemini-1]; `gfSent` is enough for this and for the consequences on arithmetic (`gf_stp0WO_prv`, `gf_pa_prv`, `gf_u2_prv`), and Π¹₁-CA₀ derives it (`pi1_gf`) [Lean, no second reader yet; N:gf-everywhere]."),
(D,"over RCA₀, KT(Σ) makes the canonical codes a well-order, and they are linearly ordered without it.",
"over RCA₀, Kruskal's theorem for the terms over c, g (one place), f (three places) makes the canonical codes a well-order, and they are linearly ordered without it. (Until the afternoon of 24 December the hypothesis was KT(Σ); the reading was of that form. Section 10, which maps expressions to these terms, is new and has had no reader but its author; N:gf-everywhere.)"),
]
o=[]
for f,a,b in T:
    n=open(R+f).read().count(a); print(n,f,a[:60]); assert n==1
    o.append(f"**{f}.** Old:\n\n```\n{a}\n```\nNew:\n\n```\n{b}\n```\n")
p=R+'lanes/main/agents-2026-12-23/gf-everywhere/NOTE.md'; s=open(p).read()
assert s.count('\nTEXTS\n')==1
s=s.replace('\nTEXTS\n','\n'+'\n'.join(o)+'\n')
def rep(a,b):
    global s
    assert s.count(a)==1,a; s=s.replace(a,b)
rep("(501 lines before and after: 495; 63.9 against 63.1 thousand bytes)","(501 lines, before 495; 64 thousand bytes, before 63)")
rep("For the first seed also 2,500 sources, 2,390 of them not legal: 697,418 embedded pairs for 10.5, none false.","Also twice 2,500 sources, 4,779 of these 5,000 not legal: 1,365,359 embedded pairs for 10.5, none false.")
rep(" (The second seed was stopped by its time limit after two of three parts.)","")
rep("`RoadRootWeakBase.lean` needs `import LogicUnity.CrossRepo.RoadWeakBaseGfSen`; I changed no existing Lean file.","I changed no existing Lean file. The committed `RoadRootWeakBase.lean` does not import `RoadWeakBaseGfSen`; an uncommitted version of it in the working tree, not mine, already does.")
rep("No root file imports it (section 5).","For the root file see section 5.")
open(p,'w').write(s)
q=R+'lanes/main/agents-2026-12-23/finite-paper/PROOF.md'; s=open(q).read()
rep("an embedding of the new trees gives one of the old (induction on the right side).","if two trees over c, g, f, read in this way, are embedded over Σ, they are embedded as they stand (induction on the right side). Whether KT(c,g,f) implies KT(Σ) is not said here.")
open(q,'w').write(s)
