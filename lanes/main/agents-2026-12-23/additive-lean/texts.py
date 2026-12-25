"""Proposed texts (additive-lean). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
OLD='For N ≥ 3 a proof without ordinals is open.'
NEW='For N ≥ 3 a proof without ordinals is open. With addition one relation less is enough: for n ≥ 1 the core of the patterns of order n with addition is at least as long as the standard matrices with n+1 rows (`PatMat.Add.type_std_le_core` [Lean], N:additive-lean).'
T=[('ROADMAP.md',OLD,NEW),('ROADMAP-DETAILS.md',OLD,NEW)]
LOGTEXT='**additive-lean** (25 December 2026, Claude, Opus 5.6; lanes B, D, F) [Lean]. For n ≥ 1 the standard Bashicu matrices with n+1 rows have order type at most that of the core of the patterns of order n with addition (`PatMat.Add.type_std_le_core`; `type_two_rows`, `type_three_rows` for n = 1, 2). Row 1 is ≤₁ from the last term of the normal form, row 2 adds that the last term grows, and row k+1 for k ≥ 2 adds <ₖ between the last terms. The relations are the elementary ones of `presents`, with the graph of +; nothing is assumed from Carlson 2009. Not in Lean: the sizes of the matrices in terms of theories. The conflict with a claim in print on order 2 with addition (N:additive-rows) still depends on one outside theorem and on comparisons by reading; nothing on it goes outside without the user. Modules `RoadPatMatAddSum`, `Diag`, `Refl` (F), `F4`, `Top` (D), `Step`, `Core` (B).'
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
