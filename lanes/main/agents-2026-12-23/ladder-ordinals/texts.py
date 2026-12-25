"""Proposed texts (ladder-ordinals). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP.md',
 'the strength of KT(Σ), with one upper bound, Π¹₁-CA₀ (`pi1_kt`) [Lean, second reader N:kruskal-above-read]; a derivation that is written down. **Done:** ',
 'a derivation that is written down. **Done:** KT(Σ) is equivalent over RCA₀ to the well-order of a system K⁺ (`kt_iff_kp`), which has the order type φ(4,0,0,3) on ℕ (`kp_type`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals], and Π¹₁-CA₀ derives KT(Σ) (`pi1_kt`) [Lean, second reader N:kruskal-above-read]; '),
('ROADMAP-DETAILS.md',
 'This is more than the lower bound needs; the strength of KT(Σ) is not known here.',
 'This is more than the lower bound needs. KT(Σ) is equivalent over RCA₀ to the well-order of the system K⁺ (`kt_iff_kp`), which has the order type φ(4,0,0,3) on ℕ (`kp_type`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals].'),
('ROADMAP-DETAILS.md',
 "and all of the shorter one lies below one member of the longer one. RCA₀ derives that Kruskal's theorem for all these terms is equivalent",
 "and all of the shorter one lies below one member of the longer one. Their order types on ℕ: M_Γ φ(1,1,Γ₀+1,0), F φ(1,2,1,0), K φ(4,0,0,0), K⁺ φ(4,0,0,3) (`mg_type`, `ft_type`, `kk_type`, `kp_type`); for the canonical codes alone, M_ℓ: φ(1,1,φ(ω,0)+1,0) (`ml_type`) [Lean, no second reader yet; N:ladder-ordinals]. RCA₀ derives that Kruskal's theorem for all these terms is equivalent"),
('lanes/main/weak-base/EXPOSITION.md',
 '| Covering for canonical tapes | a system M_ℓ, longer than M [no second reader yet; N:cover-lower, N:cover-upper] |',
 '| Covering for canonical tapes | a system M_ℓ, longer than M; its order type on ℕ is φ(1,1,φ(ω,0)+1,0) [`Std.Lad.ml_type`; no second reader yet; N:cover-lower, N:cover-upper, N:ladder-ordinals] |'),
('lanes/main/weak-base/EXPOSITION.md',
 '| a system M_Γ, longer than M_ℓ [no second reader yet; N:nt-order, N:gamma-upper].',
 '| a system M_Γ, longer than M_ℓ; its order type on ℕ is φ(1,1,Γ₀+1,0) [`Std.Lad.mg_type`; no second reader yet; N:nt-order, N:gamma-upper, N:ladder-ordinals].'),
('lanes/main/weak-base/EXPOSITION.md',
 'KT(Σ) is equivalent over RCA₀ to "no sequence in K⁺ descends" [`kt_iff_kp`; no second reader yet; N:kt-upper].',
 'KT(Σ) is equivalent over RCA₀ to "no sequence in K⁺ descends"; the order type of K⁺ on ℕ is φ(4,0,0,3) [`kt_iff_kp`, `Std.Lad.kp_type`; no second reader yet; N:kt-upper, N:ladder-ordinals].'),
('lanes/main/weak-base/EXPOSITION.md',
 '- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. From above: Π¹₁-CA₀ derives it (section 2). It is not claimed that so much is needed. From below there are only implications that start from the conclusion: RCA₀ derives that, if',
 '- **KT(Σ) is a hypothesis that is enough**; it is not claimed that so much is needed. Its strength: over RCA₀ it is equivalent to "no sequence in the system K⁺ descends" [`kt_iff_kp` in `RoadWeakBaseKtUpSen.lean`; no second reader yet], and on ℕ this system has the order type φ(4,0,0,3) [`Std.Lad.kp_type` in `RoadWeakBaseLadOrdType.lean`; no second reader yet]. The conclusion, the well-order of the canonical tapes, belongs to the smaller ordinal φ(1,0,1,0) [`Std.expr_type`, `Std.Mt.xi_eq`]. From above: Π¹₁-CA₀ derives KT(Σ) (section 2). What already follows from the conclusion: RCA₀ derives that, if'),
('lanes/main/weak-base/EXPOSITION.md',
 '- **No reverse direction** in section 2: it is not shown that the well-order of the canonical tapes implies KT(Σ), nor that KT(Σ) implies KT_ℓ(3).',
 '- **No reverse direction** in section 2: the well-order of the canonical tapes does not give KT(Σ), also not in ACA₀ (next point); it is not shown that KT(Σ) implies KT_ℓ(3).'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 'whether each is needed is not known.',
 'whether each is needed is not known. The order types on ℕ, from the first row to the last: φ(1,0,1,0), φ(1,1,1,0), φ(1,1,φ(ω,0)+1,0), φ(1,1,Γ₀+1,0), φ(1,2,1,0), φ(4,0,0,3) (`Std.Mt.xi_eq`, `Std.Mt.mo_type`, `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type`) [Lean].'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 'N:fu-upper, N:kt-upper.\n',
 'N:fu-upper, N:kt-upper, N:ladder-ordinals.\n'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 '| | order types φ(1,0,1,0) and φ(1,1,1,0) of the two systems of point 1 | `Std.expr_type`, `Std.Mt.mo_type`, `Std.Mt.xi_eq` | ours; the first uses modules by other models | no | none |\n',
 '| | order types φ(1,0,1,0) and φ(1,1,1,0) of the two systems of point 1 | `Std.expr_type`, `Std.Mt.mo_type`, `Std.Mt.xi_eq` | ours; the first uses modules by other models | no | none |\n| | order types of the longer systems of point 7: φ(1,1,φ(ω,0)+1,0), φ(1,1,Γ₀+1,0), φ(1,2,1,0), φ(4,0,0,3) | `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type` | ours; φ is defined in a module by other models | no | none |\n'),
]
LOGTEXT='**ladder-ordinals** (25 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:ladder-ordinals]. The order types of the longer systems of the ladder on ℕ, with ≡ as equality: M_ℓ φ(1,1,φ(ω,0)+1,0), M_Γ φ(1,1,Γ₀+1,0), F φ(1,2,1,0), K φ(4,0,0,0), K⁺ φ(4,0,0,3) (`Std.Lad.ml_type`, `mg_type`, `ft_type`, `kk_type`, `kp_type`). So KT(Σ) belongs to φ(4,0,0,3). One theorem covers all systems that are given by a condition on the root (`Top.type_eq`); no function beyond φ with four places is needed. Compared with Van der Meeren, Rathjen and Weiermann, Theorem 6 [source]: no upper bound there is contradicted; for KT(Σ) it gives φ(4,0,0,4), one step more [hand]. By hand only: the names with ϑ, and that φ(4,0,0,3) is also the largest type of a linear extension of the trees over Σ. Modules `RoadWeakBaseLadOrdOrd`, `LadOrdGen`, `LadOrdType`.'
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
