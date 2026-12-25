# RoadWeakBaseFinTap{Sum,Trm,Fml,Drv,Tre,Red,Code,Tree,Dv,Emb,Cod,Desc,Path,Val,Nd,Up}.lean from RoadWeakBaseFinSep*:
# the calculus with a function symbol for the order, with heights in the system M_l instead of M, and induction along M instead of the canonical codes.
# The laws of the heights in M_l are those of RoadWeakBaseSepHSum.
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
L=R+'lean/LogicUnity/CrossRepo/RoadWeakBase'
rd=lambda m: open(L+m+'.lean').read()
def wr(m,s): open(L+'FinTap'+m+'.lean','w').write(s)
def hdr(s,t):
    i=s.index('/-!\n'); j=s.index('-/',i); return s[:i]+'/-!\n'+t+'\n'+s[j:]
def com(s):
    s=re.sub(r'RoadWeakBaseFinSep(Sum|Trm|Fml|Drv|Tre|Red|Code|Tree|Dv|Emb|Cod|Desc|Path|Val|Nd|Up)\b',r'RoadWeakBaseFinTap\1',s)
    return s.replace('WeakBase.Fsp','WeakBase.Ftp').replace('Fsp.','Ftp.')
def sub1(s,a,b,n=1):
    assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
def F3(s): return s.replace('Fin3 (𝔐 := 𝔐) Fou','Sml 𝔐')
T='''Made by a script (`finite-tapes-h/scratch/mk.py`) from the module `RoadWeakBaseFinSep%s`, with the same names, in the namespace `Ftp`. The heights are sums of atoms of M_ℓ (`RoadWeakBaseFinTapSum`) instead of M.
The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the member n of the system M, the number 0 for a point above all of M. So transfinite induction up to 0 is induction along M.'''
# --- Sum
h=rd('SepHSum'); i=h.index('/-! ### The sums -/'); j=h.index('/-! ### The heights for transfinite induction -/'); body=h[i:j]
o=rd('FinSepSum'); a=o.index('theorem vk_lt_succ'); b=o.index('/-! ### The canonical codes, and a point above them -/'); vk=o[a:b]
c=o.index('/-! ### The heights for transfinite induction -/'); ti=o[c:].replace('WeakBase.Fsp','WeakBase.Ftp')
top='''import LogicUnity.CrossRepo.RoadWeakBaseRacSum
import LogicUnity.CrossRepo.RoadWeakBaseSepHSum

/-!
# WEAK BASE: heights in the system M_ℓ, with a point above the system M, in every model of RCA₀

For the calculus of `RoadWeakBaseFinSep*` with these heights in place of the sums over M.
* **`Vn x`: x is a sorted sum of atoms of M_ℓ.** The laws of `vs`, `vw`, `ve`, `vk` for them are those of `RoadWeakBaseSepHSum`.
* **`ix n`**: the number n + 1 stands for the member n of M, with the height n itself; the number 0 for a point above all of M, with the height ⟨2;0,G([]);0⟩. A number n + 1 where n is not in M has the least height.
* `kLt m n`: `ix m` is below `ix n`. **`kLt_cod`**: if m, n are in M and m is before n, then m + 1 is below n + 1. **`kLt_top`**: each n + 1 is below 0.
* `tiJ`, `tiW`: the heights for transfinite induction.
Made by a script (`finite-tapes-h/scratch/mk.py`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftp
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Swo (Mo sig_mo)
open LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls Om ell ml_mv mls_iff ml_seed mls_nil sig_mls mo_ml mo_top)
open LogicUnity.CrossRepo.WeakBase.Gts.SepH (mls_sg g_ell)
'''+o[o.index('export LogicUnity'):o.index('/-! ### The sums -/')]
codes='''/-! ### The members of M, and a point above them -/

/-- Every number stands for a height. -/
def Kn (_ : 𝔐.N) : Prop := (0 : 𝔐.N) = 0
theorem kn (x : 𝔐.N) : Kn x := rfl
theorem sig_kn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kn (v 0) := Fn.eqF (.const _) (.const _)
/-- ⟨2; 0, G([]); 0⟩. -/
def KM : 𝔐.N := mv (1 + 1) 0 (mv 0 0 0 0) 0
theorem ml_KM : Ml (KM : 𝔐.N) := ml_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, by rw [g_ell]; simp⟩), ml_seed, ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_nil⟩, mls_nil⟩
open Classical in
/-- **The height of a number**: 0 is above all of M, n + 1 is the member n of M. -/
noncomputable def ix (n : 𝔐.N) : 𝔐.N := if n = 0 then sg KM else if Mo (pd n) then sg (pd n) else one'
open Classical in
theorem fn_ix : Fn fun v : Fin 1 → 𝔐.N => ix (v 0) := by unfold ix sg; simp only [tm]; rdd [sig_mo.ap1, fn_pd.app1]
theorem ix_top : ix (0 : 𝔐.N) = sg KM := by rw [ix, if_pos rfl]
theorem ix_cod {n : 𝔐.N} (h : Mo n) : ix (n + 1) = sg n := by rw [ix, if_neg (succ_ne_zero _), pd_succ, if_pos h]
theorem ix_not {n : 𝔐.N} (h : ¬ Mo n) : ix (n + 1) = one' := by rw [ix, if_neg (succ_ne_zero _), pd_succ, if_neg h]
theorem vn_ix (n : 𝔐.N) : Vn (ix n) := by unfold ix; split_ifs with a b; exacts [vn_sg ml_KM, vn_sg (mo_ml b), vn_one]
/-- m is below n. -/
def kLt (m n : 𝔐.N) : Prop := vLt (ix m) (ix n)
theorem sig_kLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => kLt (v 0) (v 1) := sig_vLt.ap2 (fn_ix.app1 (.var 0)) (fn_ix.app1 (.var 1))
theorem ix_lt {m n : 𝔐.N} : vLt (ix m) (ix n) ↔ kLt m n := Iff.rfl
theorem kLt_irr {m : 𝔐.N} : ¬ kLt m m := vLt_irr
theorem kLt_tr {l m n : 𝔐.N} (h : kLt l m) (k : kLt m n) : kLt l n := vLt_tr h k
/-- **The order of M is kept.** -/
theorem kLt_cod {m n : 𝔐.N} (hm : Mo m) (hn : Mo n) (h : cE m n = .lt) : kLt (m + 1) (n + 1) := by rw [kLt, ix_cod hm, ix_cod hn, vLt, cC_sg]; exact h
/-- **All of M is below the point 0.** -/
theorem kLt_top (n : 𝔐.N) : kLt (n + 1) 0 := by
  rw [kLt, ix_top]
  by_cases h : Mo n
  · rw [ix_cod h, vLt, cC_sg]; exact mo_top h (mv_ne _ _ _ _)
  · rw [ix_not h]; exact one_sg _ _ _ _

'''
wr('Sum',top+body+vk+codes+ti)
# --- the calculus
for m,t in (('Trm','terms'),('Fml','formulas'),('Drv','derivations as codes'),('Tre','the trees'),('Red','the reduction'),('Code','sizes of codes'),('Tree','the weights of the trees'),('Dv','rules for the derivations'),('Emb','S is a part'),('Cod','codes of formulas'),('Path','the reduction along false formulas'),('Val','sets of false formulas')):
    wr(m,hdr(F3(com(rd('FinSep'+m))),'# WEAK BASE, transfinite induction along the system M with heights in M_ℓ: '+t+'\n\n'+T%m))
# --- the rule, and the embedding of the system with the formula for the order
s=com(rd('FinSepNd')).replace('SepF','SepH')
wr('Nd',hdr(s,'# WEAK BASE, transfinite induction along the system M with heights in M_ℓ: the rule\n\n'+T%'Nd'+'\n* `NN`: the code of ¬U, U: ∀x ∀y (Λ(y,x) → Sy ≺ Sx), Λ(y,x) is `Gts.SepH.lam`, "y and x are in M and y is before x".\n* **`ti_all`**: the rule TI of `Gts.SepH`, with ¬U in the end sequent.'))
s=F3(com(rd('FinSepUp'))).replace('RoadWeakBaseSepFGPi','RoadWeakBaseSepHGPi').replace('SepF','SepH')
s=sub1(s,'      have := (sig_cod (𝔐 := 𝔐))\n','')
s=sub1(s,'(Sig0.not (Sig0.and (this.ap1 (.var 1)) (Sig0.and (this.ap1 (.var 0)) (sig_clt.ap2 (.var 1) (.var 0)))))','(Sig0.not (Gts.SepH.sig_Lam.ap2 (.var 1) (.var 0)))')
s=s.replace("F's system","the system `Gts.SepH`").replace('**By F₂, S with transfinite induction along all canonical codes','**By the finite form for descents in M_ℓ, S with transfinite induction along M').replace('the point above all codes','the point above M')
wr('Up',hdr(s,'# WEAK BASE: by the finite form for descents in M_ℓ, S with transfinite induction along the system M derives no contradiction\n\n'+T%'Up'+'\n* **`dv_sep`**: what the system `Gts.SepH.Der` derives, this calculus derives with the additional formula ¬U. `nn_cls`: the false parts of ¬U.\n* **`sep_con`**: in every model of RCA₀ in which `Sml` holds, no derivation of `Gts.SepH` has the empty end sequent.'))
