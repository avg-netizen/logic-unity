"""Proposed texts (count-two). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
LOGTEXT="""25 December 2026, count-two (lane D): the count of the strength for the Lean version of chains-two, lemma by lemma [hand]. No step needs more than Π¹₂-CA₀: k coded β₂-models, one for each use of `Refl`; everything else in ACA₀, plus Σ¹₁ choice once. "N is a model" is Π¹₁ ∧ Σ¹₁, the two questions of `Agr` are Σ¹₂. The theorem on β₂-models: quoted from arXiv 2411.17415 (2.7) and 2209.04082 (Simpson VII.7.4, VII.7.6, VII.6.9; book not opened), and proved by hand from Kondo's theorem. Open for Core(R₂⁺) ≤ |Π¹₂-CA₀| in Lean terms: the bridge from the generated order in Lean to Carlson's (lane C). Note: lanes/main/agents-2026-12-23/count-two/NOTE.md."""
T=[
('chains-two-lean/NOTE.md','"N is a model" is Σ¹₂, so both questions are Σ¹₂',
 '"N is a model" is a conjunction of a Π¹₁ and a Σ¹₁ formula, so both questions are Σ¹₂'),
('chains-two-lean/NOTE.md',"*Not checked by a machine:* that the other steps (free extensions, unions, Lemma 4) are formalizable in Π¹₂-CA₀.",
 "*Not checked by a machine:* that the other steps (free extensions, unions) are formalizable in Π¹₂-CA₀. This is written out lemma by lemma in `../count-two/NOTE.md` [hand]: they need only ACA₀, and Σ¹₁ choice once. Lemma 4 is not used by `ck_wf`."),
('additive-text/TEXT.md',"The choice of all certificates at once, and the recursion in Lemma 4, need no more than this.",
 "The choice of all certificates at once, and the recursion in Lemma 4, need no more than this. For the version in Lean the count is written out lemma by lemma [hand, N:count-two]: k coded β₂-models, one for each point; all other steps in ACA₀, with Σ¹₁ choice once. The same note proves the theorem on β₂-models from Kondo's uniformization theorem."),
('patterns-text/TEXT.md',"the construction of the chains is in Lean, the count of the strength is not, N:chains-two-lean]",
 "the construction of the chains is in Lean, N:chains-two-lean; the count of the strength is by hand, lemma by lemma after the Lean proof, N:count-two]"),
]
bad=0; B={}
for f,a,b in T:
    B.setdefault(f,open(R+f).read())
    n=B[f].count(a)
    if n!=1: bad+=1; print('NOT ONCE',n,f,a[:60])
    B[f]=B[f].replace(a,b)
    if '--show' in sys.argv: print(f,'\nOLD',a,'\nNEW',b,'\n')
if '--show' in sys.argv: print(LOGTEXT)
print('checked',len(T),'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
