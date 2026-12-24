"""Proposed texts (read-section-10). Default: checks that each old text occurs exactly once. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A='lanes/main/agents-2026-12-23/'
P=A+'finite-paper/PROOF.md'; L=A+'finite-paper/LEAN-NAMES.md'; Q=A+'paper-package/REQUEST.md'; D='ROADMAP-DETAILS.md'
T=[
# 1 the formula of the induction in 10.4
(P,"*for all u, s, i, j.* The seed is ≤ each expression,",
   "*for all u, s, i, j.* In the form of 1.2 the formula for a number x is: for all u, s, i, j as in the lemma, (A) and (C) hold with v = x if x is an expression orderly at j, and (B) and (D) hold with t = x if x is a sum orderly at j. After the quantifiers this is a test (section 6). The hypothesis is used only for the parts p′, q′, c′ of v, and o′, r′ of t. The seed is ≤ each expression,"),
# 2 the example for the stages
(P,"(with n symbols g instead of n∸i the statement is false [computation]).",
   "(with n symbols g instead of n∸i the statement is false: take s = seed, e = ⟨1; s,s; []⟩, u = ⟨2; s,s; []⟩, v = ⟨1; s,e; []⟩, and X = f(g(c),g(c),c); then g(g(X)) ⊴ g(f(g(c),g(X),c)), but v < u). The assumption i ≤ j is needed too: for u = e, i = 1 and v = ⟨0; s,s; []⟩, j = 0 both trees are X, but v < u."),
# 3 status, and c in every tree
(P,"they are embedded as they stand (induction on the right side).",
   "they are embedded as they stand (induction on the right side; c is embedded in every tree over c, g, f)."),
(P,"This form of section 10 has had no reader but its author.",
   "This form of section 10 has been read once, by another session of the same model, which had seen the formal version before; it found no wrong step (`../read-section-10/NOTE.md`)."),
# 4
(P,"*One pair is enough for one break.* If i < j and t_i ⊴ t_j",
   "*One pair is enough for one break.* Let U_0, …, U_j be canonical codes. If i < j and t_i ⊴ t_j"),
# 5 the request
(Q,"nobody but the author has read them in this form. So yours would be the first independent reading.",
   "in this form they have been read once, by another session of the same model, which had seen the formal version before and found no wrong step. So yours would be the first independent reading."),
# 6 the list of names
(L,"for the trees over c, g, f, and `gfSent` for KT(c,g,f); (2): `gi_gi` | `FinTree`, `KcnSrc`, `KcnSen`, `WoKruskalMap` |",
   "for the trees over c, g, f, and `gfSent` for KT(c,g,f); (1): only the cases that are used, `gg_NU`, `gg_EE`, `QQ_EE`; (2): `gi_gi` | `FinTree`, `KcnSrc`, `KcnSen`, `WoKruskalMap` |"),
(L,"`sm`, `cp_def` | `FinScript`, `FinSource` |","`sm`, `cp_def` | `FinScript`, `FinSource`, `FinCover` |"),
(L,"| 10.3 | `HP`, `HS`, `hp_cp`, for legal sources | `FinLin` |","| 10.3 | `HP`, `HS`, `hp_cp`, for legal sources | `FinTidy`, `FinLin` |"),
(L,"with a test by program (`../gf-everywhere/NOTE.md`).","with tests by two programs (`../gf-everywhere/NOTE.md`, `../read-section-10/NOTE.md`)."),
# 7 the roadmap
(D,"is new and has had no reader but its author; N:gf-everywhere.)",
   "is new; N:gf-everywhere. It was read line by line by another session of the same model, which had seen the Lean form before: no wrong step, small clarifications; N:read-section-10.)"),
]
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
