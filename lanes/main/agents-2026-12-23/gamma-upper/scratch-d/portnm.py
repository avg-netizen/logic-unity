from lib import *
s=T('RoadWeakBaseCovUpEndNm')
s.head('''import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxDef
import LogicUnity.CrossRepo.RoadWeakBaseGamUpVal

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the good names, and the bounds for their members

After `nt-order/PROOF.md`, section 4, for the names and values of `RoadWeakBaseGamUpBoxDef`. In every model of RCA₀. Made from `RoadWeakBaseCovUpEndNm`.
* `cnt_ex`, `cnt_one`: the number of boxes with a property; if it is 1, there is only one such box in W.
* `Nm W`: **the good names**. Hereditarily `Iv`: with a box with three free places, A₃ is that of f[∗,∗,∗] alone; with a box with two free places besides, W is of kind 2 (`O2`): c, f[∗,∗,∗], h[∗,∗] are in W, h[∗,∗] is the only box with two, there is exactly one free box k, and there is at most one other box with one free place, namely g[∗], and then L ≠ Lab.
* **`bd_A`**: the members in the sums A₀, A₁, A₂ of a good name W are below V(W). In kind 2 this holds as the values of the fixed boxes and of the sets of labels are below each expression of a stage above 0.
-/

''')
s.common()
s.r('open Cue (Vf mem_lt bd_two less ell_lt)','open Cue (Vf mem_lt bd_two less)\nopen Cup (sc sc_inj)\nopen Ntg (gam)')
s.r('(Mb nc W ∧ Mb nn W ∧ K2 W)','(Mb nc W ∧ Mb bf W ∧ Mb bh W)')
s.r('Mb (kb 0 (pd (kL W)) 0) W','Mb (kb 0 (pd (kL W))) W')
s.r('.and (m _) (.and (m _) sig_k2)','.and (m _) (.and (m _) (m _))'); s.r('fn_kb.app3 (.const _) l (.const _)','fn_kb.app2 (.const _) l')
# sections with the instance: from the start of the good names
i=s.t.index('/-! ### The good names -/'); s.t=s.t.replace('variable [LS 𝔐]\n','') ; s.t=s.t.replace('/-! ### The good names -/\n','/-! ### The good names -/\n\nvariable [LS 𝔐]\n')
s.r(', fn_nu.app1','')
s.t=s.t.replace('lb_nn','lb_nc').replace('fb_nn','fb_nc').replace('nn','nc').replace('{n}','{c}')
s.r('rw [nc, lb_node, show (1 : 𝔐.N) = sc 1','rw [nc, lb_node, show (1 : 𝔐.N) = sc 1')
s.cut('theorem nu_low','theorem v_low2')
s.r('rw [l, v_E]; exact ell_lt h','rw [l, LS.v_zero]; exact gam_low h'); s.r('exact cE_lt_trans (LS.val_ell L k l) (ell_lt h)','exact cE_lt_trans (LS.val_gam L k l) (gam_low h)')
s.r('obtain ⟨⟨-, -, -, mh, -⟩, h2','obtain ⟨⟨-, -, mh⟩, h2')
s.r('(b := kb 0 (pd (kL W)) 0) ⟨by simp [kb], by simp [kb]⟩','(b := kb 0 (pd (kL W))) ⟨by simp [kb], by simp [kb]⟩')
s.r('exact bd_ins.mpr ⟨cT_lt.mpr (v_low2 pos ok), bd_ins.mpr ⟨cT_lt.mpr (nu_low pos (V_ne W) _), bd_nil _⟩⟩','exact bd_ins.mpr ⟨cT_lt.mpr (v_low2 pos ok), bd_nil _⟩')
s.r('t2_node, t3_node] at ok ⊢','t2_node] at ok ⊢')
s.save('RoadWeakBaseGamUpNm')
