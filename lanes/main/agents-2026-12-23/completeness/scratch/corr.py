import sys
C=[
('ROADMAP.md',"true in every model of RCA₀, as one sentence of second-order arithmetic [Lean, N:formal-sentence, not audited]; so provable in RCA₀ by the completeness theorem [hand].","derivable in RCA₀, as one sentence of second-order arithmetic [Lean, not audited, N:formal-sentence, N:completeness; the derivation exists by the completeness theorem, it is not written down]."),
('ROADMAP.md',"known beforehand; derivations in a formal system RCA₀; for moving maps,","known beforehand; for moving maps,"),
('ROADMAP-DETAILS.md',"By the completeness theorem they are then provable in RCA₀; this step is not in Lean;","They are derivable from the axioms of RCA₀ in a calculus of natural deduction [Lean, not audited, `level_prv`, `wo_prv`, `clos_prv`, `min_prv`; `lanes/main/agents-2026-12-23/completeness/NOTE.md`]; this uses the completeness theorem, which is proved for this language (`prv_iff`), so the derivations exist, but none is written down, and the proof that they exist is not itself a proof in RCA₀;"),
('lanes/main/stage-3/STATE.md',"and as sentences of second-order arithmetic (`formal-sentence`); derivations in a formal system are missing.","and as sentences of second-order arithmetic (`formal-sentence`); they are derivable from the axioms of RCA₀ (`completeness`, by a completeness theorem in Lean; no derivation is written down)."),
('lanes/main/stage-3/STATE.md',"in work; `mrp`, `mmp`, `nmv`, `enx` not examined), and derivations in a formal system RCA₀ for `clos`; a use","in work; `mrp`, `mmp`, `nmv`, `enx` not examined); a use"),
('lanes/main/stage-3/EXPOSITION.md',"By the completeness theorem they are then provable in RCA₀; this last step is not in Lean.","So they are derivable from the axioms of RCA₀ [`WeakBase.Syn.level_prv`†]: the completeness theorem for this language is proved in Lean [`WeakBase.Syn.prv_iff`†]. It gives that a derivation exists; none is written down."),
]
R=sys.argv[1]
if sys.argv[2]=='count':
    for f,o,n in C: print(open(R+'/'+f).read().count(o),f,o[:70])
else:
    for f,o,n in C: print(f'**`{f}`**\n\nOld:\n> {o}\n\nNew:\n> {n}\n')
