# writes NOTE.md: note_src.txt with tables of module and line, computed from the library
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
B=R+'lanes/main/agents-2026-12-23/list-names/'
src={m:open(R+f'lean/LogicUnity/CrossRepo/RoadWeakBaseLsn{m}.lean').read().split('\n') for m in ['List','Pat','Lie','Sen']}
def at(n):
    h=[(m,i+1) for m,L in src.items() for i,x in enumerate(L) if re.match(r'(noncomputable )?(theorem|def|structure|abbrev) '+re.escape(n)+r'(?![\w.\'′])',x)]
    assert len(h)==1,(n,h); return h[0]
def tab(rows,head):
    o=[head,'|---|---|---|']
    for names,t in rows:
        P=[at(n) for n in names]; ms=sorted({m for m,_ in P}); assert len(ms)==1,(names,ms)
        o.append('| '+', '.join(f'`{n}`' for n in names)+f' | `{ms[0]}` '+', '.join(str(i) for _,i in P)+f' | {t} |')
    return '\n'.join(o)
D=[(['Prs'],'a pattern with m places in it'),(['Conc'],'the conclusion of `closed_parts` for Φ and T, word for word'),
(['Lst'],'the types of the places σ of least copies of P, in any world of the family, for (P, σ) in T'),
(['BdN'],'a pair of numbers that bounds the names and the tuples in question for n members'),
(['Sub'],'c lists the members of y at the places u'),
(['LookM','LookB'],'y and y′ in two worlds have the same length, and at the same places u they have closed tuples with the same data; for β + ξ with β and β′')]
N=[(['least_val'],'least copies of one pattern in two worlds have the same ordinals'),
(['list_core'],'the list of types from the list of pairs, for a family of worlds `Sys`'),
(['resM_lists'],'**ω·ξ: Φ and T as in `closed_parts` for the set Θ, and `Lst` of T serves for all worlds**'),
(['rebB_lists'],'**β + ξ: the same, for all well-orders in which the ordinal β has a name**'),
(['resM_nat','resB_nat','rebB_nat'],'**`ResM` and `ResB` for m ≠ 0, and `RebB`, on ℕ**')]
T=[(['cut_ex'],'β can be replaced by at most its first n terms, n the number of members'),
(['num_ex'],'then the tuple and β by names over the numbers with at most n terms and exponents ≤ pair(n, n)'),
(['patB_set'],'**the patterns for β + ξ are a set**'),(['rep_all'],'**one set O for all linear orders and all β: an increasing tuple is closed iff its datum is in O**'),
(['lookM','lookB'],'closed tuples with one datum look the same, in any two worlds'),
(['lies_mul','lies_add'],'**`Lies`**: a list of names lies in a closed tuple y, and all closed tuples with the datum of y look like y'),
(['few_mul','few_add'],'**`Few`**: for each n one number lists exactly the data of closed tuples with n members')]
S=[(['repS_prv'],'representation for β + ξ with one set'),(['liesM_prv','liesB_prv'],'`Lies`, for ω·ξ and for β + ξ'),(['fewM_prv','fewB_prv'],'`Few`, for ω·ξ and for β + ξ')]
s=open(B+'scratch/note_src.txt').read()
for k,v in [('@DEFS',tab(D,'| Name | Place | Meaning |')),('@THMS',tab(T,'| Theorem | Place | Content |')),('@N',re.search(r'(\d+) declarations',open(B+'scratch/Ax.log').read()).group(1)),('@STD',tab(N,'| Theorem | Place | Content |')),('@SENS',tab(S,'| Derivable in RCA₀ | Line | Content |'))]:
    assert s.count(k)==1,k; s=s.replace(k,v)
open(B+'NOTE.md','w').write(s)
