#!/usr/bin/env python3
"""Edits lanes/main/mixed/EXPOSITION.md (sections 0, 5, 7); each old text must occur exactly once."""
P='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/mixed/EXPOSITION.md'
C=[
('There is a proof on paper, over the weak theory RCA₀, that a form of Kruskal\'s theorem for finite trees implies that the standard forms have no infinite descending sequence (section 5).',
 'For the simplest base there is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal\'s theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀ (section 5).'),
('two relative bounds for the covering principle, on paper (section 5): KT(Σ) implies it, and it implies that τ has no descending sequence in the canonical notation. No exact strength.',
 'two relative bounds for the covering principle over the base ε, "in each sequence of canonical tapes one is covered by a later one" (section 5). KT(Σ) implies it [`cov_good`†], and it implies that no sequence of canonical tapes, the notation for τ, descends (`no_descent_of_good`†, in `lanes/main/agents-2026-12-23/audit-finite-2/scratch/Aud2.lean`). Both hold on paper over RCA₀ and in Lean in every model of RCA₀; a derivation in RCA₀ itself is in work. No exact strength.'),
('| The same: (b) [`cov_clash`], linearity [`cod_lin`], both together with KT(Σ) [`kt_wo`]. Notes: `finite-models`, `finite-scripts` | Lean | no second reader yet |',
 '| The same: (b) [`cov_clash`], linearity [`cod_lin`], both together with KT(Σ) [`kt_wo`]. Notes: `finite-models`, `finite-scripts` | Lean | statements, definitions and the lemmas below them: `audit-finite-2`, no error found; a session of the same model |'),
]
s=open(P).read()
for a,b in C: assert s.count(a)==1,(s.count(a),a[:50])
for a,b in C: s=s.replace(a,b)
open(P,'w').write(s);print('3 edits')
