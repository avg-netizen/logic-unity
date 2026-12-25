"""Proposed texts (max-types). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP.md',
 'which has the order type φ(4,0,0,3) on ℕ (`kp_type`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals]',
 'which has the order type φ(4,0,0,3) on ℕ (`kp_type`); this is also the maximal order type of the trees over Σ (`kt_max`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals, N:max-types]'),
('ROADMAP-DETAILS.md',
 'which has the order type φ(4,0,0,3) on ℕ (`kp_type`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals].',
 'which has the order type φ(4,0,0,3) on ℕ (`kp_type`); this is also the maximal order type of the trees over Σ, the greatest order type of a linear order that extends the embedding (`kt_max`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals, N:max-types].'),
('ROADMAP-DETAILS.md',
 'M_ℓ: φ(1,1,φ(ω,0)+1,0) (`ml_type`) [Lean, no second reader yet; N:ladder-ordinals].',
 'M_ℓ: φ(1,1,φ(ω,0)+1,0) (`ml_type`) [Lean, no second reader yet; N:ladder-ordinals]. The two for M_Γ and M_ℓ are also the maximal order types of the two coverings themselves (`rec_max`, `cod_max`) [Lean, no second reader yet; N:max-types].'),
('lanes/main/weak-base/EXPOSITION.md',
 'its order type on ℕ is φ(1,1,1,0) [`Std.Mt.mo_type`; no second reader yet; N:m-type]',
 'its order type on ℕ is φ(1,1,1,0) [`Std.Mt.mo_type`; no second reader yet; N:m-type]. This is also the *maximal order type* of these terms, the greatest order type of a linear order that extends the embedding [`MaxTy.fo_max`, `MaxTy.sw_max`; no second reader yet; N:max-types]'),
('lanes/main/weak-base/EXPOSITION.md',
 'its order type on ℕ is φ(1,1,φ(ω,0)+1,0) [`Std.Lad.ml_type`; no second reader yet; N:cover-lower, N:cover-upper, N:ladder-ordinals]',
 'its order type on ℕ is φ(1,1,φ(ω,0)+1,0), and this is also the maximal order type of the covering [`Std.Lad.ml_type`, `MaxTy.cod_max`; no second reader yet; N:cover-lower, N:cover-upper, N:ladder-ordinals, N:max-types]'),
('lanes/main/weak-base/EXPOSITION.md',
 'its order type on ℕ is φ(1,1,Γ₀+1,0) [`Std.Lad.mg_type`; no second reader yet; N:nt-order, N:gamma-upper, N:ladder-ordinals].',
 'its order type on ℕ is φ(1,1,Γ₀+1,0), and this is also the maximal order type of the covering and of these terms [`Std.Lad.mg_type`, `MaxTy.rec_max`, `MaxTy.nt_max`; no second reader yet; N:nt-order, N:gamma-upper, N:ladder-ordinals, N:max-types].'),
('lanes/main/weak-base/EXPOSITION.md',
 'the order type of K⁺ on ℕ is φ(4,0,0,3) [`kt_iff_kp`, `Std.Lad.kp_type`; no second reader yet; N:kt-upper, N:ladder-ordinals].',
 'the order type of K⁺ on ℕ is φ(4,0,0,3), and this is also the maximal order type of the trees over Σ [`kt_iff_kp`, `Std.Lad.kp_type`, `MaxTy.kt_max`; no second reader yet; N:kt-upper, N:ladder-ordinals, N:max-types].'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 '(`Std.Mt.xi_eq`, `Std.Mt.mo_type`, `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type`) [Lean].',
 '(`Std.Mt.xi_eq`, `Std.Mt.mo_type`, `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type`) [Lean]. The same six are the maximal order types of the terms, coverings and trees themselves, that is, the greatest order types of linear orders that extend them (`MaxTy.gf_max`, `fo_max`, `cod_max`, `rec_max`, `fu_max`, `kt_max`) [Lean].'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 'N:kt-upper, N:ladder-ordinals.',
 'N:kt-upper, N:ladder-ordinals, N:max-types.'),
('lanes/main/agents-2026-12-23/kruskal-text/TEXT.md',
 'some older modules that eight of the proofs use',
 'some older modules that nine of the proofs use'),
('lanes/main/agents-2026-12-23/kruskal-text/TEXT.md',
 'No second session has read this.\n',
 'The *maximal order type* of a well-partial-order is the greatest order type of a linear order that extends it. For the terms in T₁ with embedding it is φ(1,0,1,0) as well, so the upper bound just named is reached [Lean; that ϑ(Ω³+Ω) is φ(1,0,1,0): hand]. For the terms in T₂ it is φ(1,1,1,0), also if embeddings may exchange the two places of h [Lean]. No second session has read this.\n'),
('lanes/main/agents-2026-12-23/kruskal-text/TEXT.md',
 '| Order type of N₂, with ≡ as equality; the names φ(1,0,1,0) and φ(1,1,1,0) | `Std.Mt.mo_type`, `Std.Mt.mo_rank`; `Std.Mt.xi_eq`, `Std.Mt.mu_fix` | no |\n',
 '| Order type of N₂, with ≡ as equality; the names φ(1,0,1,0) and φ(1,1,1,0) | `Std.Mt.mo_type`, `Std.Mt.mo_rank`; `Std.Mt.xi_eq`, `Std.Mt.mu_fix` | no |\n| Maximal order types of the terms in T₁ and in T₂, for T₂ also with exchange in h; the definition | `MaxTy.gf_max`; `MaxTy.fo_max`, `MaxTy.sw_max`; `MaxTy.MaxType` | no |\n'),
('lanes/main/agents-2026-12-23/kruskal-text/TEXT.md',
 'eight theorems of the table rest in part on modules',
 'nine theorems of the table rest in part on modules'),
('lanes/main/agents-2026-12-23/kruskal-text/TEXT.md',
 'and `Std.expr_type`, which uses it, on at least thirty. The row on the type of N₂ is not in this count;',
 'and `Std.expr_type` and `MaxTy.gf_max`, which use it, on at least thirty. The type of N₂ and the maximal order type for T₂ are not in this count;'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 '| | order types of the longer systems of point 7: φ(1,1,φ(ω,0)+1,0), φ(1,1,Γ₀+1,0), φ(1,2,1,0), φ(4,0,0,3) | `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type` | ours; φ is defined in a module by other models | no | none |\n',
 '| | order types of the longer systems of point 7: φ(1,1,φ(ω,0)+1,0), φ(1,1,Γ₀+1,0), φ(1,2,1,0), φ(4,0,0,3) | `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type` | ours; φ is defined in a module by other models | no | none |\n| | the same six numbers are the maximal order types of the terms, coverings and trees themselves | `MaxTy.gf_max`, `fo_max`, `cod_max`, `rec_max`, `fu_max`, `kt_max` | ours; φ is defined in a module by other models, and `gf_max` uses `qi_type`, which rests on more of them | no | the upper bound for c, g, f, for c, g, h, f and for c, g, h, k, f follows from Theorem 6 of Van der Meeren, Rathjen and Weiermann |\n'),
]
LOGTEXT='**max-types** (25 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:max-types]. The maximal order types (greatest order type of a linear extension) of the well-quasi-orders of the ladder themselves, on ℕ: terms over c, g, f φ(1,0,1,0) (`gf_max`); over c, g, h, f φ(1,1,1,0), also with exchange in h (`fo_max`, `sw_max`); **covering of the canonical codes φ(1,1,φ(ω,0)+1,0)** (`cod_max`); **covering of all recognized tapes φ(1,1,Γ₀+1,0)** (`rec_max`); all terms over c, g, h, k, f φ(1,2,1,0) (`fu_max`); trees over Σ φ(4,0,0,3) (`kt_max`). Definition and two rules in `RoadWeakBaseMaxTyDef`; the names and maps of the earlier equivalences are used as they are. The upper bound for KT(Σ) from the paper of Van der Meeren, Rathjen and Weiermann is one step higher because T(W) there has an additional least tree; it is about a larger order, and there is no conflict with the conjecture in that paper [source, read again]. Modules `RoadWeakBaseMaxTyDef`, `MaxTyRow`, `MaxTyTape`.'
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
