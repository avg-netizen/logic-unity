# writes NOTE.md: note_src.txt with tables of module and line, computed from the library
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
B=R+'lanes/main/agents-2026-12-23/omega-rest/'
src={m:open(R+f'lean/LogicUnity/CrossRepo/RoadWeakBaseOmr{m}.lean').read().split('\n') for m in ['Aca','Iso','Std','Sys','Rep','Sen']}
def at(n):
    h=[(m,i+1) for m,L in src.items() for i,x in enumerate(L) if re.match(r'(noncomputable )?(theorem|def|structure|abbrev) '+re.escape(n)+r'(?![\w.\'′])',x)]
    assert len(h)==1,(n,h); return h[0]
def tab(rows,head):
    o=[head,'|---|---|---|']
    for names,t in rows:
        P=[at(n) for n in names]; ms=sorted({m for m,_ in P}); assert len(ms)==1,(names,ms)
        o.append('| '+', '.join(f'`{n}`' for n in names)+f' | `{ms[0]}` '+', '.join(str(i) for _,i in P)+f' | {t} |')
    return '\n'.join(o)
D=[(['LeaFM'],'some function of the model takes each closed tuple over ω + Y to its least copy; one order Y'),
(['IsoP','IsoR'],'h codes an order isomorphism from the places of y to those of c; h keeps "x′ − x ≤ y′ − y" and "y = x + ω^e"'),
(['IsoB','IsoM'],'and the map: S x = y iff S (h x) = h y; for β and β′ in two worlds; for ω·ξ'),
(['Sam'],'the five kinds of facts of `DatB` hold at the same places of y and c, in two worlds'),
(['PatB'],'P is the datum of a closed tuple over the numbers in their usual order, for some β₀'),
(['rks'],'on ℕ: the rank function of ω + Y; (0, n) has rank n, (1, u) has rank ω + φ(u)'),
(['Sys'],'what the comparison with `rep S` uses about a family of countable worlds; proved for both maps (`sysM`, `sysB β`)'),
(['InvS'],'the hypothesis `inv` of `closed_parts` on Φ, word for word, in the lowest universe')]
T=[(['leaFM_of'],'Y linear: a function that gives the first r elements whenever Y has r elements gives `LeaFM`'),
(['leaFM_iff_fst'],'**Y linear and infinite: `LeaFM` iff one function gives the first m elements of Y for all m**'),
(['leaFM_fin'],'Y a well-order without increasing m-tuple for some m: `LeaFM` holds'),
(['leaFM_iff'],'**`LeaFM` for all well-orders Y ⇔ ACA₀**'),
(['iso_idn'],'an order isomorphism of places is the identity, and the lengths agree'),
(['isoB_iff','isoM_iff'],'**two closed tuples in two worlds have a common datum iff there is an isomorphism**; orders linear'),
(['two_closedB'],'β + ξ: an increasing tuple with the datum of a closed tuple is closed, also in another world (proof by the reader of `audit-combined-15`)'),
(['rep_mul'],'**one set O for all linear Y: an increasing tuple of names is closed iff its datum is in O**; O is the set of data that occur over ω + ω'),
(['rep_add'],'β + ξ: an increasing tuple is closed iff its datum is a pattern (`PatB`)')]
N=[(['sum_rk'],'the order type of ω + Y is ω + κ'),(['sh_true'],'x = ω·z for names iff for their values'),
(['closedM_true'],'**`ClosedM` is `ClS (ω · ·)`** for the set of values'),
(['isoB_true','isoM_true'],'**a common datum of closed tuples, in two worlds, is `IsoS`**'),(['copM_true'],'**`CopM` is `IsoS (ω · ·)`**, so by `rep_iso` "copies of one pattern"'),
(['keepM_true','keepB_true'],'**`KeepM`, `KeepB` for g are `Carries` for the function f of the ordinals that g names**'),
(['keepM_emb','keepB_emb'],'**g keeps all patterns iff it names an embedding of `rep S`** (with `rep_recover`)'),
(['typM_true','typB_true'],'the same type (`TypM`, `TypB`) iff a common type (P, σ) in the sense of `HasType`'),
(['leaM_true','leaT_true'],'"least list of the type t" iff the points are the places σ of the least copy of P'),
(['partsM_true','partsB_true'],'**the properties Φ of `closed_parts` are, on these worlds, the sets Θ of types; "minimal" is the same**')]
S=[(['leaFM_prv'],'ACA₀ ⇔ one function to all least copies over every well-order ω + Y'),(['fstM_prv'],'the form for one infinite linear order Y'),
(['isoM_prv','isoB_prv'],'isomorphism, for ω·ξ and for β + ξ'),(['repM_prv','repB_prv'],'representation, for ω·ξ and for β + ξ')]
s=open(B+'scratch/note_src.txt').read()
for k,v in [('@DEFS',tab(D,'| Name | Place | Meaning |')),('@THMS',tab(T,'| Theorem | Place | Content |')),('@STD',tab(N,'| Theorem | Place | Content |')),('@SENS',tab(S,'| Derivable in RCA₀ | Line | Content |'))]:
    assert s.count(k)==1,k; s=s.replace(k,v)
open(B+'NOTE.md','w').write(s)
