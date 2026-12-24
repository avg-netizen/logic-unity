import re
B='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/'
O=B+'agents-2026-12-23/pages-shape/scratch/'
class P:
    def __init__(s,f): s.t=open(O+f).read()
    def rep(s,a,b): assert s.t.count(a)==1,(s.t.count(a),a[:80]); s.t=s.t.replace(a,b)
    def cut(s,a,b,new=''):   # cut from the start of a up to the start of b
        assert s.t.count(a)==1,(s.t.count(a),a[:80]); i=s.t.index(a); j=s.t.index(b,i); x=s.t[i:j]; s.t=s.t[:i]+new+s.t[j:]; return x
# ---- Mixed
m=P('mixed-before.md')
top=m.cut("A name in brackets is a theorem (or definition) in Lean,","## 0. The question","""A name in brackets is a theorem (or definition) in Lean, in a module of `lean/LogicUnity/CrossRepo/`; *(hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem, a dagger † a theorem whose statement was read only by the session that wrote it. All authors and readers were sessions of one language model; no outside reader has gone through the page (who has read what: Appendix C).

""")
rec=m.cut("If no row of the base steps begins with 0,1,2,3, as for the base ε, there is a program with a table","\n\n**Comparison.**"," Recognition can be done with a number of steps that is polynomial in the number of rows, for the base ε and for every base steps without a row that begins with 0,1,2,3 (Appendix A).")
m.rep("for every base steps without a row","for all base steps without a row")
cmp_=m.cut("Once two tapes with ℓ and m rows are read as terms and evaluated,","For two different functions F and G the ranks","For the base ε this, too, can be done with a polynomial number of steps (Appendix A). ")
can=m.cut(" (The canonical tape is another name of the rank among Mixed tapes;"," For every base:\n"," (The canonical tape is another name of the rank among Mixed tapes, and it is found with a polynomial number of steps; Appendix A.)")
m.rep("**A use.** Carlson's ranked β-calculus is an infinitary proof system whose derivations carry ordinals. The ordinals can be replaced","""**A use.** The *ranked β-calculus*, after Carlson, is a proof system for propositional formulas with infinite conjunctions and disjunctions. A step may have infinitely many premises, and each line of a derivation carries an ordinal, its rank; each premise must have a smaller rank than the conclusion. Derivations with infinitely long branches are not excluded beforehand; the ranks exclude them. The canonical tapes can serve as ranks. Only their order is used: a tape is a label that gets smaller from a conclusion to its premises, and what its rows say about embeddings plays no part. The ordinals can be replaced""")
rcm=m.cut("*In every model of RCA₀* there is a relation of the same kind but with another map:","*Tapes that are not canonical.*")
non=m.cut("*Tapes that are not canonical.*","**Who has read what.**","In every model of RCA₀ there is a relation of the same kind with another map. For tapes that are not canonical ⊑ does not work, but another relation read from the rows does. Both: Appendix B.\n\n")
who=m.cut("**Who has read what.**","**Is KT(Σ) the right hypothesis?**")
who=who.replace("**Who has read what.**\n\n","",1)
readers=top.split('*(source)* a quoted theorem. ',1)[1].strip()
non=non.replace('For them this fails, and not only for ⊑:','For them the rule "if U is covered by V, then V is not before U" fails, and not only for ⊑:')
rcm=rcm.replace("(in the examples at the end of section 2 the 21 rows for the letter 0 are a kid block, and the row for the letter 1 is a link row)","(all three are explained below)")
app=f"""## Appendix A. Bounds on numbers of steps

The programs of section 3 that have a polynomial bound, and what is known without one. ℓ and m are numbers of rows, b is the number of rows of a base step.

| Task | Bound | Name |
|---|---|---|
| Recognition, if no row of the base steps begins with 0,1,2,3 | 20·(2ℓ+b+20)⁶ | [`decodeFast_cost`] |
| Comparison of two terms already read and evaluated | 2·ℓ·m calls | [`calls_cmp`] |
| Comparison of two tables, base ε | 85·(2(ℓ+m)+24)⁶ | [`cmpQi_cost`] |
| Canonical tape, base ε | 54·(2ℓ+22)⁶ | [`canonQi_cost`] |

*Recognition.* {rec.strip()}

*Comparison.* {cmp_.strip()}

*Canonical tape.* {can.strip()[1:-1]}

## Appendix B. Covering in the rows: other models, and tapes that are not canonical

These paragraphs continue "Covering, seen in the rows" in section 5.

{rcm.strip()}

*Pieces, kid blocks, link rows.* A *piece* is what one `move` adds behind the tape of its first term p; if a term is copied, its pieces are copied with it. A *kid block* is the block of a letter that stands for a kᵢ, and the row of a letter that points back is a *link row* (some other rows that begin with 0 count as link rows, too). In the example `move s s (s) 01` of section 2 there is one piece, the rows 9 to 46; in it the rows 25 to 45 are a kid block, and row 46 is a link row. The tape of `move t s () ()` with t = `move s s () ()` has 56 rows. Its pieces begin in the rows 9, 25 and 36: the piece of the inner term t, that of the outer term, and in this the copy of the first. The definition does not mention terms: the first row of a piece is found from the lengths of the rows and the numbers in them *(definition: `agents-2026-12-23/rows-cover-models/NOTE.md`, "The relation"; the example, and the description by terms on 826 canonical terms, were computed, `pages-shape/scratch/pieces.py`)*.

{non.strip()}

## Appendix C. Who has read what

{readers}

For section 5:

{who.strip()}

"""
m.rep("## Sources\n",app+"## Sources\n")
open(B+'mixed/EXPOSITION.md','w').write(m.t)
# ---- Track A
t=P('track-a-before.md')
tt=t.cut("A name in brackets is a theorem or definition in Lean,","## 1. The question","""A name in brackets is a theorem or definition in Lean, in a module of `lean/LogicUnity/CrossRepo/` (with a star: in the file `Extra.lean` named in Appendix B); *(known)* marks a fact from the literature that is not proved here. All authors and readers were sessions of one language model; no outside reader has gone through the page (Appendix B). The page makes no statement about consistency strength and claims no novelty.

""")
prog=t.cut(" A program decides for a given pattern with a chosen point whether","\n4. *Only the upper points"," A program decides whether some increasing map of the marks moves a given name, and if so finds the diagram (Appendix A).")
law=t.cut("**A law in place of law 5.**","**Over all linear orders.** The rules of","**More on the actions** (Appendix A). In place of law 5 there is a law that holds in all four families and in the second, third and fourth action: each arrow is the least strictly increasing map with its values on the names that become marks [`LeastR`]. It does not single out patterns. And the second and the third action can be made over every linear order; the versions that we have there do not have this law.\n\n")
ords=t.cut("**Over all linear orders.** The rules of","## 6. What is open")
t.rep("if the arrows are least (see below).","if the arrows are least (Appendix A).")
tread=tt.split('is not proved here. ',1)[1].strip().replace(" The page makes no statement about consistency strength and claims no novelty.","")
app=f"""## Appendix A. More on the actions of section 5

*A program for the third action.* {prog.strip()}

{law.strip()}

{ords.strip()}

## Appendix B. Files and readers

{tread}

"""
t.rep("## Sources\n",app+"## Sources\n")
open(B+'track-a/EXPOSITION.md','w').write(t.t)
# ---- nothing lost
for f,g in(('mixed-before.md','mixed/EXPOSITION.md'),('track-a-before.md','track-a/EXPOSITION.md')):
    a,b=open(O+f).read(),open(B+g).read(); n=lambda s:set(re.findall(r'`[^`\n]+`',s))
    print(g,len(a),len(b),'names lost:',n(a)-n(b))
    sp=lambda s:[x.strip() for x in re.split(r'(?<=[.:;])\s+|\n|\|',s) if len(x.strip())>25]
    print(' sentences of the old page not found as they were:'); [print('  -',x[:200]) for x in sp(a) if x not in b]
