# texts.py: old -> new; each old text must occur exactly once
R='../../../../..'
T=[
('ROADMAP.md','nor the usual system with set variables and comprehension for formulas without quantifiers over sets [Lean, `nd_u2_prv`, no second reader yet])','nor the usual system with set variables, induction for all formulas, and comprehension for formulas without quantifiers over sets [Lean, `nd_u2_prv`, second reader N:read-gentzen-sets])'),
('ROADMAP.md','and comprehension axioms for formulas without quantifiers over sets (`nd_u2_prv` [Lean], N:gentzen-sets, no second reader of the Lean text yet)','and comprehension axioms for formulas without quantifiers over sets; parameters of both sorts are allowed, and the system is given on codes only (`nd_u2_prv` [Lean], N:gentzen-sets, second reader N:read-gentzen-sets)'),
]
import os
d=os.path.dirname(os.path.abspath(__file__))
for f,o,n in T:
    c=open(os.path.join(d,R,f)).read().count(o); print(c,f,o[:60]); assert c==1
if __name__=='__main__':
    open(os.path.join(d,'texts.md'),'w').write('\n\n'.join('**%s**\n\nOld: %s\n\nNew: %s'%t for t in T)+'\n')
