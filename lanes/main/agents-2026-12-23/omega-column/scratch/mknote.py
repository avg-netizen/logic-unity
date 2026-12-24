# fills the tables of NOTE.md with module and line, computed from the library
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
B=R+'lanes/main/agents-2026-12-23/omega-column/'
src={m:open(R+f'lean/LogicUnity/CrossRepo/RoadWeakBaseOmc{m}.lean').read().split('\n') for m in ['Dat','Nam','Bel','Min','Rec','Sen']}
def at(n):
    h=[(m,i+1) for m,L in src.items() for i,x in enumerate(L) if re.match(r'(theorem|def|structure) '+re.escape(n)+r'(?![\w.\'′])',x)]
    assert len(h)==1,(n,h); return h[0]
def tab(rows,head):
    o=[head,'|---|---|---|']
    for names,t in rows:
        P=[at(n) for n in names]; ms=sorted({m for m,_ in P}); assert len(ms)==1,names
        o.append('| '+', '.join(f'`{n}`' for n in names)+f' | `{ms[0]}` '+', '.join(str(i) for _,i in P)+f' | {t} |')
    return '\n'.join(o)
D=[(['ValM','CopM'],'x is a value of ω·ξ; c is a copy of y: a copy without a map over ω + Y, with the same facts y_q = ω·y_p and "y_q is a value"'),
(['CanP'],'κ over ω + ω is the canonical tuple of the datum P and uses r elements of the second ω'),
(['LeastM','LeaPM'],'c is the least copy of y; c is the least closed tuple with the datum P; least means: at no place above another one'),
(['OccM'],'some closed tuple has the datum P'),
(['LeaAtM','CmpAtM','OccAtM','CmpPAtM'],'for one Y: least copies; one set comparing least copies of closed tuples; one set for occurrence; one set comparing least copies of data'),
(['OccLt'],'some closed tuple with the datum P has all members less than a'),
(['MinAtM','MinM'],'for each closed y and each nonempty set C of the model of copies of y there is c in C such that each c′ in C which is at no place above c is c; for one Y; for all well-orders Y'),
(['KeepM','KeepB'],'g keeps all patterns, for ω·ξ; for ξ ↦ β + ξ and ξ ↦ β′ + ξ'),
(['Ap'],'v = σ u for u in Y; `SeqR (Ap D σ)` applies σ to each exponent, `RM (Ap D σ)` to those in Y only')]
T=[(['cop_iff','can_fn'],'closed tuples with datum P = images of the canonical tuple; P ↦ (r, κ) is a function of the model without Y'),
(['fin_lt'],'finite exponents are less than the number of members'),
(['sup_ex'],'Y linear: each finite list of names has a least closed superset'),
(['lea_mul','cmp_mul','occ_mul','cmpP_mul','all_mul'],'Y a well-order: the four statements; all together'),
(['cmp_all'],'one set compares the least copies of all data for all well-orders Y'),
(['occ_all'],'one set and one function decide occurrence for all linear orders Y'),
(['occ_below'],'Y a well-order, a a name: one set decides which data occur below a'),
(['sum_wo'],'Y a well-order ⇒ ω + Y a well-order'),
(['minM_iff'],'**`MinM` ⇔ IΣ⁰₂**'),
(['minM_fix'],'for closed tuples with k members minimal elements exist'),
(['rigid'],'no exponent in Y ⇒ y is its only copy'),
(['rec_mul','rec_add'],'**recovery** for ω·ξ and for β + ξ, Y and Y′ linear, β a name'),
(['ext_mul','ext_add'],'each function σ of the model gives a function g of the model on the names'),
(['sig_uniq','sig_uniqM'],'g determines σ'),
(['two_closed'],'for ω·ξ an increasing tuple with the datum of a closed tuple is closed, also in another world')]
S=[(['supM_prv'],'least closed supersets, Y linear'),(['leaM_prv','cmpM_prv','occM_prv','cmpPM_prv'],'the four statements, for all well-orders Y'),
(['cmpAll_prv','occAll_prv'],'the forms with one set for all Y'),(['belM_prv'],'occurrence below each name'),(['minM_prv'],'IΣ⁰₂ ⇔ minimal elements'),(['minMN_prv'],'for each k: minimal elements for closed tuples with k members'),(['recM_prv','recB_prv'],'recovery for ω·ξ and for β + ξ')]
C='''* Official build of the six modules: completed, 4164 jobs, no warnings in them (`scratch/build2.log`, not committed).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 344 declarations (`scratch/Ax.lean`, `Ax.log`). No `sorry`, no `native_decide`.
* Kernel replay with leanchecker: six modules, all accepted (`scratch/kernel-final.log`).
* No statement is empty by its hypotheses: `rec_mul` and `rec_add` are equivalences, `ext_mul` and `ext_add` give functions g for each σ; `minM_iff` has a principle on the other side.
* A second reader has to look at `CopM`, `LeaPM`, `MinAtM`, `KeepM`, `KeepB`, `OccLt`, and at the statements of the `tru_…` theorems.'''
s=open(B+'scratch/note_src.txt').read()
a="(`two_mul`). With x′"; assert s.count(a)==1
a="*β + ξ*: the proof is the same (`two_add`), with"; assert s.count(a)==1
s=s.replace(a,"*β + ξ*: the proof is the same, with")
a="In addition σ takes β to β′, since the datum of a closed tuple with 0 and β says S 0 = β."; assert s.count(a)==1
s=s.replace(a,"A closed tuple for β is closed for 0, so `two_zero` serves in place of `two_mul`. In addition σ takes β to β′, since the datum of a closed tuple with 0 and β says S 0 = β.")
for k,v in [('@DEFS',tab(D,'| Name | Place | Meaning |')),('@THMS','In every model of RCA₀.\n\n'+tab(T,'| Theorem | Place | Content |')),('@SENS',tab(S,'| Derivable in RCA₀ | Line | Content |')),('@CHECKS',C)]:
    assert s.count(k)==1; s=s.replace(k,v)
for n in set(re.findall(r'`(?:Omc\.)?([A-Za-z]\w*)`',s.split('## 7.')[0])):
    if not any(re.search(r'(theorem|def|structure) '+n+r'(?![\w\'])',x) for L in src.values() for x in L): print('not in Omc:',n)
open(B+'NOTE.md','w').write(s)
