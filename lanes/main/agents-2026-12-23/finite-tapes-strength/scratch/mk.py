# RoadWeakBaseFinGam{Sum,...,Up}.lean from RoadWeakBaseFinTap*: heights in M_Γ instead of M_l, transfinite induction along M_l instead of M.
# The laws of the heights in M_Γ are those of RoadWeakBaseSepKSum.
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
L=R+'lean/LogicUnity/CrossRepo/RoadWeakBase'
rd=lambda m: open(L+m+'.lean').read()
def wr(m,s): open(L+'FinGam'+m+'.lean','w').write(s)
def hdr(s,t):
    i=s.index('/-!\n'); j=s.index('-/',i); return s[:i]+'/-!\n'+t+'\n'+s[j:]
def sub1(s,a,b,n=1):
    assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
M='Sum|Trm|Fml|Drv|Tre|Red|Code|Tree|Dv|Emb|Cod|Desc|Path|Val|Nd|Up'
def com(s):
    s=re.sub(r'RoadWeakBaseFinTap('+M+r')\b',r'RoadWeakBaseFinGam\1',s)
    s=s.replace('WeakBase.Ftp','WeakBase.Ftg').replace('Ftp.','Ftg.').replace('Sml 𝔐','Smg 𝔐').replace('SepH','SepK')
    return s
T='''Made by a script (`finite-tapes-strength/scratch/mk.py`) from the module `RoadWeakBaseFinTap%s`, with the same names, in the namespace `Ftg`. The heights are sums of atoms of M_Γ (`RoadWeakBaseFinGamSum`) instead of M_ℓ.
The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the member n of the system M_ℓ, the number 0 for a point above all of M_ℓ. So transfinite induction up to 0 is induction along M_ℓ.'''
# --- Sum
h=rd('SepKSum'); i=h.index('/-! ### The sums -/'); j=h.index('/-! ### The heights for transfinite induction -/'); body=h[i:j]
o=rd('FinTapSum'); a=o.index('theorem vk_lt_succ'); b=o.index('/-! ### The members of M, and a point above them -/'); vk=o[a:b]
c=o.index('/-! ### The heights for transfinite induction -/'); ti=com(o[c:])
codes=o[b:c]
codes=codes.replace('The members of M,','The members of M_ℓ,')
k0=codes.index('/-- ⟨2; 0, G([]); 0⟩. -/'); k1=codes.index('open Classical in',k0)
codes=codes[:k0]+'''/-- κ = ⟨2; 0, G([ℓ,0]); 0⟩ (`Ntg.kap`). -/
noncomputable def KM : 𝔐.N := kap
theorem mg_KM : Mg (KM : 𝔐.N) := mg_kap
'''+codes[k1:]
for x,y in (('sig_mo','sig_ml'),('Mo ','Ml '),('ml_KM','mg_KM'),('mo_ml','ml_mg'),('mo_top h (mv_ne _ _ _ _)','ml_kap h'),('all of M,','all of M_ℓ,'),('of M is','of M_ℓ is'),('member n of M.','member n of M_ℓ.')): codes=codes.replace(x,y)
codes=sub1(codes,'exact one_sg _ _ _ _','exact (cC_sg 0 _).trans (seed_mv (1 + 1) 0 Ntg.ell1 0)')
exp=o[o.index('export LogicUnity'):o.index('/-! ### The sums -/')]
top='''import LogicUnity.CrossRepo.RoadWeakBaseRacSum
import LogicUnity.CrossRepo.RoadWeakBaseSepKSum

/-!
# WEAK BASE: heights in the system M_Γ, with a point above the system M_ℓ, in every model of RCA₀

For the calculus of `RoadWeakBaseFinTap*` with these heights in place of the sums over M_ℓ.
* **`Vn x`: x is a sorted sum of atoms of M_Γ.** The laws of `vs`, `vw`, `ve`, `vk` for them are those of `RoadWeakBaseSepKSum`.
* **`ix n`**: the number n + 1 stands for the member n of M_ℓ, with the height n itself; the number 0 for a point above all of M_ℓ, with the height κ (`Ntg.kap`). A number n + 1 where n is not in M_ℓ has the least height.
* `kLt m n`: `ix m` is below `ix n`. **`kLt_cod`**: if m, n are in M_ℓ and m is before n, then m + 1 is below n + 1. **`kLt_top`**: each n + 1 is below 0.
* `tiJ`, `tiW`: the heights for transfinite induction.
Made by a script (`finite-tapes-strength/scratch/mk.py`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftg
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Cml (Ml sig_ml)
open LogicUnity.CrossRepo.WeakBase.Ntg (Mg Mgs kap mg_kap mg_mv mgs_iff mg_seed mgs_nil sig_mgs ml_mg ml_kap)
open LogicUnity.CrossRepo.WeakBase.Gts.SepK (mgs_sg)
'''+exp
wr('Sum',top+body+vk+codes+ti)
# --- the calculus
for m,t in (('Trm','terms'),('Fml','formulas'),('Drv','derivations as codes'),('Tre','the trees'),('Red','the reduction'),('Code','sizes of codes'),('Tree','the weights of the trees'),('Dv','rules for the derivations'),('Emb','S is a part'),('Cod','codes of formulas'),('Path','the reduction along false formulas'),('Val','sets of false formulas')):
    wr(m,hdr(com(rd('FinTap'+m)),'# WEAK BASE, transfinite induction along the system M_ℓ with heights in M_Γ: '+t+'\n\n'+T%m))
# --- the sizes: those of expressions and sums are the ones of the module for M_l
d=rd('FinTapDesc'); i=d.index('/-! ### The number of symbols -/'); j=d.index('/-- **The height of a number.** -/')
names=re.findall(r'^(?:theorem|noncomputable def|noncomputable abbrev) ([\w\']+)',d[i:j],re.M)
s=d[:i]+d[j:]
names=[n for n in names if n not in ('lz_tiJ','lz_tiW')]
own=d[d.index('theorem lz_tiJ'):d.index('theorem lz_vs_le')]   # with the heights ix of M_Γ
s=com(s)
s=sub1(s,'open LogicUnity.CrossRepo.WeakBase.Swo (Mo)\nopen LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls ml_mv ml_seed sig_ml)\n','open LogicUnity.CrossRepo.WeakBase.Ntg (Mg Mgs kap ell1 mg_mv mg_seed sig_mg)\nopen LogicUnity.CrossRepo.WeakBase.Cml (ell)\nexport LogicUnity.CrossRepo.WeakBase.Ftp.Tib ('+' '.join(names)+')\n')
s=sub1(s,'import LogicUnity.CrossRepo.RoadWeakBaseFinGamTree\n','import LogicUnity.CrossRepo.RoadWeakBaseFinGamTree\nimport LogicUnity.CrossRepo.RoadWeakBaseFinTapDesc\n')
k=s.index('/-- **The height of a number.** -/'); v='variable {Λ'
if v not in s[:k]:
    vl=re.search(r'^section\nvariable \{Λ.*$',d,re.M).group(0); s=s[:k]+vl+'\n'+com(own)+s[k:]
s=sub1(s,'4 * n + 20 := by','4 * n + 40 := by')
s=sub1(s,'rw [lz_sg, KM, qs_mv, sy_mv, sy_s0, lz_zero]; exact le_wit (4 * n + 5) (by ring)','rw [lz_sg, KM, kap, ell1, ell]; simp only [qs_mv, lz_tm, sy_s0, lz_zero]; exact le_wit (4 * n + 1) (by ring)')
s=sub1(s,'.trans (le_wit 15 (by ring))','.trans (le_wit 35 (by ring))'); s=sub1(s,'rw [lz_one]; exact le_wit (4 * n + 15)','rw [lz_one]; exact le_wit (4 * n + 35)')
s=sub1(s,'le_wit (220 * m + 210)','le_wit (220 * m + 190)')
for x,y in ((r'\bMl\b','Mg'),(r'\bml_mv\b','mg_mv'),(r'\bml_seed\b','mg_seed'),(r'\bsig_ml\b','sig_mg'),(r'\bml_','mg_'),(r'\bM_ℓ','M_Γ')): 
    q=s.index('/-- **The height of a number.** -/'); s=s[:q]+re.sub(x,y,s[q:])
wr('Desc',hdr(s,'''# WEAK BASE, transfinite induction along the system M_ℓ with heights in M_Γ: the sizes of the heights, in every model of RCA₀

* The sizes `qs`, `lz` of expressions and sums are those of `RoadWeakBaseFinTapDesc`. `lz_ix`, `ix_G`, `lz_tO`, `si_tO`, `slow`: as there.
* **`Smg`: the finite form for descents in M_Γ**: for each k there is n such that no sequence of n members of M_Γ descends in which the member number i has at most k + i symbols.
* **`dsc_of_ftm`**: `Smg` excludes descents of heights with at most 2^(k^(i+1)) symbols.
Made by a script (`finite-tapes-strength/scratch/mk.py`) from `RoadWeakBaseFinTapDesc`.''').replace('def Sml (','def Smg (').replace('`Sml`','`Smg`'))
# --- the rule, and the embedding of the system with the formula for the order
wr('Nd',hdr(com(rd('FinTapNd')),'# WEAK BASE, transfinite induction along the system M_ℓ with heights in M_Γ: the rule\n\n'+T%'Nd'+'\n* `NN`: the code of ¬U, U: ∀x ∀y (Λ(y,x) → Sy ≺ Sx), Λ(y,x) is `Gts.SepK.lam`, "y and x are in M_ℓ and y is before x".\n* **`ti_all`**: the rule TI of `Gts.SepK`, with ¬U in the end sequent.'))
s=com(rd('FinTapUp')).replace('**By the finite form for descents in M_ℓ, S with transfinite induction along M derives','**By the finite form for descents in M_Γ, S with transfinite induction along M_ℓ derives')
wr('Up',hdr(s,'# WEAK BASE: by the finite form for descents in M_Γ, S with transfinite induction along the system M_ℓ derives no contradiction\n\n'+T%'Up'+'\n* **`dv_sep`**: what the system `Gts.SepK.Der` derives, this calculus derives with the additional formula ¬U. `nn_cls`: the false parts of ¬U.\n* **`sep_con`**: in every model of RCA₀ in which `Smg` holds, no derivation of `Gts.SepK` has the empty end sequent.'))
print(names)
