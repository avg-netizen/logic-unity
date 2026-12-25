# RoadWeakBaseFinSep{Sum,Trm,Fml,Drv,Tre,Red,Code,Tree,Dv,Emb,Cod}.lean from RoadWeakBaseRac* and RoadWeakBaseTibC*:
# A's calculus with a function symbol for the order, with heights in the system M, and induction up to a point above all canonical codes.
# The laws of the heights in M are F's text (separation-full/scratch/RoadWeakBaseSepFSum.lean, lane separation-full), up to "The heights for transfinite induction".
import re,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
L=R+'lean/LogicUnity/CrossRepo/RoadWeakBase'
W='LogicUnity.CrossRepo.WeakBase.'
rd=lambda m: open(L+m+'.lean').read()
def wr(m,s): open(L+'FinSep'+m+'.lean','w').write(s)
def hdr(s,t):
    i=s.index('/-!\n'); j=s.index('-/',i); return s[:i]+'/-!\n'+t+'\n'+s[j:]
def com(s):
    s=s.replace('Model.{u}','Model.{0}').replace('\nuniverse u\n','')
    s=re.sub(r'RoadWeakBaseRac(Sum|Trm|Fml|Drv|Tre|Red)',r'RoadWeakBaseFinSep\1',s)
    s=re.sub(r'RoadWeakBaseTibC(\w+)',r'RoadWeakBaseFinSep\1',s)
    s=s.replace('WeakBase.Rac','WeakBase.Fsp').replace('RoadWeakBaseRac','RoadWeakBaseFinSep')
    return re.sub(r'(?<![\w.])Rac\.','Fsp.',s)
if 'Sum' in sys.argv:
    f=open(R+'lanes/main/agents-2026-12-23/separation-full/scratch/RoadWeakBaseSepFSum.lean').read()
    a=f.index('/-! ### The sums -/'); b=f.index('/-! ### The heights for transfinite induction -/')
    body=f[a:b]
    o=rd('RacSum'); i=o.index('/-! ### The heights for transfinite induction -/'); j=o.index('/-! ### Descending sequences -/')
    top='''import LogicUnity.CrossRepo.RoadWeakBaseRacSum
import LogicUnity.CrossRepo.RoadWeakBaseSepFMap

/-!
# WEAK BASE: heights in the system M, with a point above all canonical codes, in every model of RCA₀

For A's calculus `RoadWeakBaseRac*` with these heights in place of the sums over canonical expressions.
* **`Vn x`: x is a sorted sum of atoms of M.** The laws of `vs`, `vw`, `ve`, `vk` for them; F's text (lane `separation-full`), after `RoadWeakBaseRasSum`.
* **`ix n`**: the number n + 1 stands for the canonical code n, with its image in M as height; the number 0 for a point above all of them, with the height ⟨2;0,0;0⟩. A number n + 1 where n is no code has the least height.
* `kLt m n`: `ix m` is below `ix n`. **`kLt_cod`**: if m, n are canonical codes and m is before n, then m + 1 is below n + 1. **`kLt_top`**: each n + 1 is below 0.
* `tiJ`, `tiW`: the heights for transfinite induction, as in `RoadWeakBaseRacSum`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Swo (Mo Ms mo_mv ms_iff mo_seed ms_nil sig_mo sig_ms)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF (jj fn_jj mo_jj jj_cmp jj_top KM mo_KM ms_sg)
export LogicUnity.CrossRepo.WeakBase.Rac (vLt sig_vLt cC_zero_cons cC_cons_zero cC_one cC_cons vLt_tr vLt_le le_vLt cC_le_tr vLt_irr cC_gt' cC_total' vLt_cons vLt_same zero_vLt Hle Hlt hle_zero hlt_zero hle_cons hlt_cons lt_cons_r
  vs_ex vs fn_vs vs_zl vs_zr vs_left vs_right_lt eqc cons_eq cons_lt eq_tr one' vS sg vw ve fn_vS fn_vw fn_ve sg_ne zero_sg cC_sg pos_vw pos_ve le_mv seed_mv vk fn_vk vk_zero vk_succ vom one_sg)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
    # the two laws of vk with heights are proved again
    k1=o.index('theorem vk_lt_succ'); k2=o.index('/-- **An atom above each number**'); vk=o[k1:k2]
    k3=o.index('theorem vk_om'); k4=o.index('/-! ### The canonical codes -/'); vk+=o[k3:k4]
    codes='''/-! ### The canonical codes, and a point above them -/

/-- Every number stands for a height. -/
def Kn (_ : 𝔐.N) : Prop := (0 : 𝔐.N) = 0
theorem kn (x : 𝔐.N) : Kn x := rfl
theorem sig_kn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kn (v 0) := Fn.eqF (.const _) (.const _)
/-- The code n as a height. -/
noncomputable def pos (n : 𝔐.N) : 𝔐.N := sg (jj 0 (cp 0 (srcT n)))
theorem fn_pos : Fn fun v : Fin 1 → 𝔐.N => pos (v 0) := by unfold pos sg; simp only [tm]; rdd [fn_jj.app2, fn_cp.app2, fn_srcT.app1]
theorem hp_src (n : 𝔐.N) : HP 0 (cp 0 (srcT n)) := hp_cp (srcT_leg n) 0
theorem vn_pos (n : 𝔐.N) : Vn (pos n) := vn_sg (mo_jj (hp_src n))
open Classical in
/-- **The height of a number**: 0 is above all codes, n + 1 is the code n. -/
noncomputable def ix (n : 𝔐.N) : 𝔐.N := if n = 0 then sg KM else if Cod (pd n) then pos (pd n) else one'
open Classical in
theorem fn_ix : Fn fun v : Fin 1 → 𝔐.N => ix (v 0) := by unfold ix; rdd [sig_cod.ap1, fn_pos.app1, fn_pd.app1]
theorem ix_top : ix (0 : 𝔐.N) = sg KM := by rw [ix, if_pos rfl]
theorem ix_cod {n : 𝔐.N} (h : Cod n) : ix (n + 1) = pos n := by rw [ix, if_neg (succ_ne_zero _), pd_succ, if_pos h]
theorem ix_not {n : 𝔐.N} (h : ¬ Cod n) : ix (n + 1) = one' := by rw [ix, if_neg (succ_ne_zero _), pd_succ, if_neg h]
theorem vn_ix (n : 𝔐.N) : Vn (ix n) := by unfold ix; split_ifs; exacts [vn_sg mo_KM, vn_pos _, vn_one]
/-- m is below n. -/
def kLt (m n : 𝔐.N) : Prop := vLt (ix m) (ix n)
theorem sig_kLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => kLt (v 0) (v 1) := sig_vLt.ap2 (fn_ix.app1 (.var 0)) (fn_ix.app1 (.var 1))
theorem ix_lt {m n : 𝔐.N} : vLt (ix m) (ix n) ↔ kLt m n := Iff.rfl
theorem kLt_irr {m : 𝔐.N} : ¬ kLt m m := vLt_irr
theorem kLt_tr {l m n : 𝔐.N} (h : kLt l m) (k : kLt m n) : kLt l n := vLt_tr h k
/-- **The order of the codes is kept.** -/
theorem kLt_cod {m n : 𝔐.N} (hm : Cod m) (hn : Cod n) (h : cLt m n) : kLt (m + 1) (n + 1) := by
  rw [kLt, ix_cod hm, ix_cod hn, vLt, pos, pos, cC_sg, jj_cmp (hp_src m) (hp_src n)]
  have := Rac.ix_lt.mpr h
  rw [Rac.vLt, Rac.ix, Rac.ix, cC_sg] at this; exact this
/-- **Every code is below the point 0.** -/
theorem kLt_top (n : 𝔐.N) : kLt (n + 1) 0 := by
  rw [kLt, ix_top]
  by_cases h : Cod n
  · rw [ix_cod h, vLt, pos, cC_sg]; exact jj_top _ _ (hp_src n)
  · rw [ix_not h]; exact one_sg _ _ _ _

'''
    s=top+body.replace('theorem lt_cons_r','theorem lt_cons_r')+vk+codes+o[i:j]+'end LogicUnity.CrossRepo.WeakBase.Fsp\n'
    wr('Sum',s)
A='''A's calculus S + TI (`%s`) with the heights of `RoadWeakBaseFinSepSum`, in every model of RCA₀.

The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the canonical code n, the number 0 for a point above all codes. So transfinite induction up to 0 is induction along ALL canonical codes.
Made by a script (`finite-separation/scratch/mk.py`) from the module named, with the same names, in the namespace `Fsp`.'''
for m,t in (('Trm','terms'),('Fml','formulas'),('Drv','derivations as codes'),('Tre','the trees'),('Red','the reduction')):
    if m in sys.argv:
        s=com(rd('Rac'+m)); wr(m,hdr(s,'# WEAK BASE, transfinite induction along all canonical codes with heights in M: '+t+'\n\n'+A%('RoadWeakBaseRac'+m)))
for m,t in (('Code','sizes of codes'),('Tree','the weights of the trees'),('Dv','rules for the derivations'),('Emb','S is a part'),('Cod','codes of formulas'),('Path','the reduction along false formulas'),('Val','sets of false formulas')):
    if m in sys.argv:
        s=com(rd('TibC'+m)).replace('open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)','open LogicUnity.CrossRepo.WeakBase.Uni (Fou)').replace('Tgf','Fou').replace('Feq.si','si').replace('terms over c, g, f','terms over c, g, h, f'); wr(m,hdr(s,'# WEAK BASE, transfinite induction along all canonical codes with heights in M: '+t+'\n\n'+(A%('RoadWeakBaseTibC'+m)).replace("namespace `Fsp`","namespace `Fsp.Tib`")))
