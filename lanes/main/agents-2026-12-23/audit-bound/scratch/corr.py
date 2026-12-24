#!/usr/bin/env python3
"""corr.py: the corrections of ../NOTE.md; each old sentence must occur exactly once in its file. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/';A='lanes/main/agents-2026-12-23/'
C=[
('ROADMAP.md',"Open: κ⁺ many if μ < κ⁺; then the set on which two levels disagree must depend on both.",
 "Open: κ⁺ many if μ < κ⁺; then the i-th level cannot disagree with all later ones on one set y_i in L[U]; sets y_i outside L[U], and sets that depend on both levels, are not excluded."),
('ROADMAP.md',"For each e < μ there are small levels of length > e that disagree with U and with each other (`disagree_below`)",
 "For each e < μ there are small levels of length > e that disagree with U and with each other (`disagree_below`; that their length can be taken below μ is not in Lean, but each disagreement with U on a common set already occurs at some length below μ, `low` in `audit-bound/scratch/Bnd.lean`)"),
('ROADMAP.md',"the least ordinal that is not the image of κ under a function in L[U].",
 "the least ordinal above κ onto which no function in L[U] maps κ."),
('ROADMAP.md',"two measures normal up to their own κ⁺ have the same levels (`agree_own_plus`)",
 "two measures, each normal on κ at a length at least its own κ⁺ of L[·], have the same levels and agree on them (`agree_own_plus`; no measure on all subsets is assumed)"),
('ROADMAP.md',"[Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/agree-bound/NOTE.md`]",
 "[Lean; second reader: `lanes/main/agents-2026-12-23/audit-bound/NOTE.md`; `lanes/main/agents-2026-12-23/agree-bound/NOTE.md`]"),
('ROADMAP.md',"[Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`]",
 "[Lean; second reader: `lanes/main/agents-2026-12-23/audit-bound/NOTE.md`; `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`]"),
(A+'disagree-many/NOTE.md',"Open: κ⁺ many if μ < κ⁺; then the set on which two levels disagree must depend on both of them.",
 "Open: κ⁺ many if μ < κ⁺; then the i-th level cannot disagree with all later ones on one set y_i in L[U]; sets y_i outside L[U], and sets that depend on both levels, are not excluded."),
(A+'disagree-many/NOTE.md',"This is the only place where i < μ is used.",
 "This is the only place where i < μ is needed; elsewhere i < κ⁺ is enough."),
]
if __name__=='__main__':
    for f,a,b in C: print(open(R+f).read().count(a),f,a[:60])
    n=''.join(f'{i}. `{f}`\n   - old: {a}\n   - new: {b}\n' for i,(f,a,b) in enumerate(C,1))
    open('/tmp/claude-1002/s/862958720427/scratchpad/corr.md','w').write(n)
