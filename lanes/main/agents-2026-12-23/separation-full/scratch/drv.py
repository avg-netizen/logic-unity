import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=R+'lean/LogicUnity/CrossRepo/'; D=R+'lanes/main/agents-2026-12-23/separation-full/scratch/'
s=open(C+'RoadWeakBaseGtsDrv.lean').read()
s=s[s.index('/-! ### The end sequent -/'):s.index('end LogicUnity.CrossRepo.WeakBase.Gts')]
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index('/-- The axiom for sets, as a list. -/'); j=s.index('/-- One step of `need`'); s=s[:i]+s[j:]
r("(N (q4 x)))\n  else 0\n","(N (q4 x)))\n  else if hd x = L 12 then cons (ins false (q3 x) 0 (q1 x)) (Gtz.rem (ng (hyp (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x))))\n  else 0\n")
r("(fn_ins _).app3, fn_ng.app1])\n  refine ⟨F, hF, fun x x0 => ?_⟩","(fn_ins _).app3, fn_ng.app1, fn_hyp.app2])\n  refine ⟨F, hF, fun x x0 => ?_⟩")
r("theorem need_xs","""/-- **The rule TI**: from ¬∀y(Λ(y,a) → A(y)), A(a) to A(t). -/
theorem need_ti : Mem X (need (dTi A a t d)) ↔ X = ins false t 0 A ∨ Mem X (need d) ∧ X ≠ ng (hyp A (fv a)) ∧ X ≠ ins false (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins false (fv a) 0 A), -ne_eq]
theorem need_xs""")
i=s.index('/-- **The variable with the code a (`fv i`'); j=s.index('/-- One step of `Der`'); s=s[:i]+s[j:]
r("Fresh (fX (q2 x)) (q1 x) (Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (need (q4 x))))\n","""Fresh (fX (q2 x)) (q1 x) (Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (need (q4 x)))) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q4 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (hyp (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (need (q4 x)))))
""")
r("fn_need.app1, (fn_ins _).app3, fn_ng.app1])","fn_need.app1, (fn_ins _).app3, fn_ng.app1, fn_hyp.app2])")
r("**d is a derivation of S.**","**d is a derivation of S with the rule TI.**")
r("/-- **There are no other derivations.** -/","""/-- **TI, for every formula A of S with one loose number variable**: the variable a occurs neither in A nor in the end sequent of the premise without ¬∀y(Λ(y,a) → A(y)), A(a). -/
theorem der_ti : Der (dTi A a t d) ↔ Fm 1 0 A ∧ Tm 0 t ∧ Der d ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need d) → X ≠ ng (hyp A (fv a)) → X ≠ ins false (fv a) 0 A → ¬ Oc (fv a) X := by
  rw [der_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
/-- **There are no other derivations.** -/""")
r("(∃ F T e, d = dEs F T e) ∨ ∃ F a e, d = dAs F a e := by","(∃ F T e, d = dEs F T e) ∨ (∃ F a e, d = dAs F a e) ∨ ∃ A a t e, d = dTi A a t e := by")
r("  rcases der_iff.mp h with "+" | ".join(["h"]*12),"  rcases der_iff.mp h with "+" | ".join(["h"]*13))
def lst(n,last): # nested injections
    x="⟨%s, h.1⟩"%", ".join(["_"]*last)
    return x
a=".inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, h.1⟩))))))))))]"
b=".inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))))))))),\n    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h.1⟩)))))))))))]"
r(a,b)
head='''import LogicUnity.CrossRepo.RoadWeakBaseUnpSetCode
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb
import LogicUnity.CrossRepo.RoadWeakBaseSepOrd
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# WEAK BASE: second-order arithmetic on codes with the rule of transfinite induction along the canonical codes, in every model of RCA₀

The terms, the formulas, the axioms and the rules 0 to 11 are those of the system S (`RoadWeakBaseGtsDrv`), with the same codes. One rule is new.
* `lam`: Λ(y,x), "y and x are canonical codes and y is before x", a formula ∃z θ, θ bounded, without set variables; y is the variable 0, x the variable 1. `sat_lam`: its meaning in each model of RCA₀.
* `lc t`: the code of Λ(y,t), y bound outside; **`lc_eq`: it is `go` of `lam`**. `hyp A t`: the code of ∀y(Λ(y,t) → A(y)).
* **`dTi A a t d`**, the rule TI: from Γ, ¬∀y(Λ(y,a) → A(y)), A(a), where a is new, to Γ, A(t). **A is any formula of S, also with quantifiers over sets.**
* `need`, `Der`: the end sequent and the derivations; `need_ti`, `der_ti`, `der_cases`, and the clauses of `RoadWeakBaseGtsDrv` for the others.
* **`der_s`, `need_s`**: a derivation of S is a derivation of this system, the same number with the same end sequent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Syn (Fml Bdd sat_ex nil cns Sentence)
open LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase.Unprov (cF bnd ins_bnd ins_cF tm_bnd go gc cS)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The formula Λ -/

/-- **"y and x are canonical codes and y is before x."** -/
def Lam {𝔐 : Model} [RCA0 𝔐] (y x : 𝔐.N) : Prop := Cod y ∧ Cod x ∧ cLt y x
section
open Fnf Fnf.Pit
noncomputable def pLam : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Lam (v 0 : 𝔐.N) (v 1) := by unfold Lam; pfr [Sep.pCod.ap1, Sep.pcLt.ap2]
end
/-- **Λ(y,x)**: y and x are canonical codes and y is before x; y is the variable 0, x the variable 1. -/
@[irreducible] noncomputable def lam : Fml Syn.Tm 2 0 := pLam.pos.θ.ex
theorem lam_shape : ∃ θ : Fml Syn.Tm 3 0, Bdd θ ∧ lam = θ.ex := ⟨_, pLam.pos.b, by rw [lam]⟩
theorem ar_lam : Gtz.Ar lam = true := by rw [lam]; exact (Fnf.Pit.ar_bdd pLam.pos.b rfl :)
theorem sat_lam (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Syn.Sat lam v V ↔ Lam (v 0) (v 1) := by rw [lam]; exact sat_ex.trans (pLam.pos.sat 𝔐 v V).symm

variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

/-- The code of Λ with both places open. -/
@[irreducible] noncomputable def LC : 𝔐.N := cF (k := 0) (![bnd 1, bnd 0] : Fin 2 → ℕ → 𝔐.N) 2 lam
/-- **The code of Λ(y,t)**, y open. -/
@[irreducible] noncomputable def lc (t : 𝔐.N) : 𝔐.N := Gtz.ins t 1 LC
/-- **The code of ∀y(Λ(y,t) → A(y)).** -/
@[irreducible] noncomputable def hyp (A t : 𝔐.N) : 𝔐.N := Al (Or' (ng (lc t)) A)
theorem fn_lc : Fn fun v : Fin 1 → 𝔐.N => lc (v 0) := by unfold lc; exact Gtz.fn_ins.app3 (.var 0) (.const _) (.const _)
theorem fn_hyp : Fn fun v : Fin 2 → 𝔐.N => hyp (v 0) (v 1) := by unfold hyp; gdd [fn_lc.app1, fn_ng.app1]
theorem L1 : (L 1 : 𝔐.N) = 1 := by simp [L]
theorem lc_both (t : 𝔐.N) : lc t = go (cns t nil) lam ∧ Gtz.ins t 1 (Gtz.ng (LC : 𝔐.N)) = Gtz.ng (go (cns t nil) lam) := by
  rw [lc, ← L1, LC]
  refine ins_cF lam fun i j l => ?_
  induction i using Fin.cases with
  | zero => exact ins_bnd l
  | succ i =>
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact Gtz.Std.ins_bv_same _ _
theorem hyp_eq (A t : 𝔐.N) : hyp A t = Al (Or' (ng (lc t)) A) := by rw [hyp]
/-- **It is the code of the formula Λ.** -/
theorem lc_eq (t : 𝔐.N) : lc t = go (cns t nil) lam := (lc_both t).1

/-- **The rule TI**: from ¬∀y(Λ(y,a) → A(y)), A(a) to A(t). -/
abbrev dTi (A a t d : 𝔐.N) : 𝔐.N := dn 12 A a t d 0

'''
sh='''⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩'''
ts="rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [%s]"
def ln(h,i,k=None): return "  · have i := i4 (Gts.%s.mp h).%s;"%(h,i)+(" have k := i5 (Gts.%s.mp h).%s;"%(h,k) if k else "")+" "+ts%("i, k" if k else "i")+"\n"
ns=ln('der_or','2.2')+ln('der_and','2.1','2.2')+ln('der_ex','2.2')+ln('der_all','2.1')+ln('der_ind','2.2.1','2.2.2.1')+ln('der_cut','2.1','2.2')+"  · "+ts%""+"\n"+ln('der_me','2')+ln('der_nm','2')+ln('der_es','2.2')+ln('der_as','2.1')
ns=ns.replace("simp []","simp")
tail='''
/-! ### S is a part -/

theorem need_s (d : 𝔐.N) : Gts.Der d → need d = Gts.need d := by
  refine strong1 (R := fun d => Gts.Der d → need d = Gts.need d) (by gdd [Gts.sig_der.ap1, fn_need.app1, Gts.fn_need.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gts.derT_zero (Gts.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rcases Gts.der_cases h with '''+sh+''' <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [need_ax, Gts.need_ax]
'''+ns+'''/-- **A derivation of S is a derivation of the system with TI**, with the same end sequent (`need_s`). -/
theorem der_s (d : 𝔐.N) : Gts.Der d → Der d := by
  refine strong1 (R := fun d => Gts.Der d → Der d) (by gdd [Gts.sig_der.ap1, sig_der.ap1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gts.derT_zero (Gts.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rcases Gts.der_cases h with '''+sh+''' <;> simp only [q4_dn, q5_dn] at i4 i5
  · exact der_ax.mpr (Gts.der_ax.mp h)
  · have g := Gts.der_or.mp h; exact der_or.mpr ⟨g.1, g.2.1, i4 g.2.2⟩
  · have g := Gts.der_and.mp h; exact der_and.mpr ⟨g.1, i4 g.2.1, i5 g.2.2⟩
  · have g := Gts.der_ex.mp h; exact der_ex.mpr ⟨g.1, g.2.1, i4 g.2.2⟩
  · have g := Gts.der_all.mp h; refine der_all.mpr ⟨g.1, i4 g.2.1, ?_⟩; rw [need_s _ g.2.1]; exact g.2.2
  · have g := Gts.der_ind.mp h; refine der_ind.mpr ⟨g.1, g.2.1, i4 g.2.2.1, i5 g.2.2.2.1, ?_⟩; rw [need_s _ g.2.2.2.1]; exact g.2.2.2.2
  · have g := Gts.der_cut.mp h; exact der_cut.mpr ⟨g.1, i4 g.2.1, i5 g.2.2⟩
  · exact der_xs.mpr (Gts.der_xs.mp h)
  · have g := Gts.der_me.mp h; exact der_me.mpr ⟨g.1, i4 g.2⟩
  · have g := Gts.der_nm.mp h; exact der_nm.mpr ⟨g.1, i4 g.2⟩
  · have g := Gts.der_es.mp h; exact der_es.mpr ⟨g.1, g.2.1, i4 g.2.2⟩
  · have g := Gts.der_as.mp h; refine der_as.mpr ⟨g.1, i4 g.2.1, ?_⟩; rw [need_s _ g.2.1]; exact g.2.2
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.der_s
'''
s=s.replace("mem_rem","Gtz.mem_rem")
open(D+'RoadWeakBaseSepFDrv.lean','w').write(head+s+tail)
