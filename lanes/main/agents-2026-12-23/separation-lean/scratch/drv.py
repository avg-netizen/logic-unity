R='/home/other/storage/projects/palace2/projects/logic-unity/'
s=open(R+'lean/LogicUnity/CrossRepo/RoadWeakBaseGtzDrv.lean').read()
s=s[s.index('/-! ### The end sequent -/'):s.index('end LogicUnity.CrossRepo.WeakBase.Gtz')]
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("  else if hd x = L 6 then app (rem (q1 x) (N (q4 x))) (rem (ng (q1 x)) (N (q5 x)))\n","  else if hd x = L 6 then app (rem (q1 x) (N (q4 x))) (rem (ng (q1 x)) (N (q5 x)))\n  else if hd x = L 7 then cons (ins (q3 x) 0 (q1 x)) (rem (ng (hyp (q1 x) (fv (q2 x)))) (rem (ins (fv (q2 x)) 0 (q1 x)) (N (q4 x))))\n")
r("fn_ins.app3, fn_ng.app1])\n  refine ⟨F, hF, fun x x0 => ?_⟩","fn_ins.app3, fn_ng.app1, fn_hyp.app2])\n  refine ⟨F, hF, fun x x0 => ?_⟩")
r("theorem need_cut","""/-- **The rule TI**: from ¬∀y(Λ(y,a) → A(y)), A(a) to A(t). -/
theorem need_ti : Mem X (need (dTi A a t d)) ↔ X = ins t 0 A ∨ Mem X (need d) ∧ X ≠ ng (hyp A (fv a)) ∧ X ≠ ins (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins (fv a) 0 A), -ne_eq]
theorem need_cut""")
r("def Fresh (a A l","def _FR (a A l")
i=s.index('/-- **The variable a occurs neither in A nor in a formula'); j=s.index('/-- One step of `Der`')
s=s[:i]+s[j:]
r("  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x))\n","""  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q4 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ Fresh (q2 x) (q1 x) (rem (ng (hyp (q1 x) (fv (q2 x)))) (rem (ins (fv (q2 x)) 0 (q1 x)) (need (q4 x)))))
""")
r("fn_need.app1, fn_ins.app3, fn_ng.app1])","fn_need.app1, fn_ins.app3, fn_ng.app1, fn_hyp.app2])")
r("**d is a derivation of PAT.**","**d is a derivation of PAT with the rule TI.**")
r("/-- **There are no other derivations.** -/","""/-- TI: the variable a occurs neither in A nor in the end sequent of the premise without ¬∀y(Λ(y,a) → A(y)), A(a). -/
theorem der_ti : Der (dTi A a t d) ↔ Fm 1 A ∧ Tm 0 t ∧ Der d ∧ ¬ Oc a A ∧ ∀ X, Mem X (need d) → X ≠ ng (hyp A (fv a)) → X ≠ ins (fv a) 0 A → ¬ Oc a X := by
  rw [der_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
/-- **There are no other derivations.** -/""")
r("(∃ A a t e f, d = dInd A a t e f) ∨ ∃ C e f, d = dCut C e f := by","(∃ A a t e f, d = dInd A a t e f) ∨ (∃ C e f, d = dCut C e f) ∨ ∃ A a t e, d = dTi A a t e := by")
r("  rcases der_iff.mp h with h | h | h | h | h | h | h\n","  rcases der_iff.mp h with h | h | h | h | h | h | h | h\n")
r(".inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, h.1⟩)))))]",".inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))))),\n    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h.1⟩))))))]")
head='''import LogicUnity.CrossRepo.RoadWeakBaseUnprovCode
import RoadWeakBaseSepOrd
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# WEAK BASE, transfinite induction below K, part 2: the system PAT with the rule of transfinite induction along N₀, and its derivations as codes, in every model of RCA₀

The terms, the formulas, the axioms and the rules 0 to 6 are those of `RoadWeakBaseGtzDrv`, with the same codes. One rule is new.
* `lam`: Λ(y,x), "y and x are notations below K and y is before x", a formula ∃z θ, θ bounded, without set variables; y is the variable 0, x the variable 1. `sat_lam`: its meaning in each model of RCA₀.
* `lc t`: the code of Λ(y,t), y bound outside; **`lc_eq`: it is `go` of `lam`**. `hyp A t`: the code of ∀y(Λ(y,t) → A(y)).
* **`dTi A a t d`**, the rule TI: from Γ, ¬∀y(Λ(y,a) → A(y)), A(a), where a is new, to Γ, A(t).
* `need`, `Der`: the end sequent and the derivations; `need_ti`, `der_ti`, `der_cases`, and the clauses of `RoadWeakBaseGtzDrv` for the others.
* **`der_pat`, `need_pat`**: a derivation of PAT is a derivation of this system, the same number with the same end sequent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Sep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Syn (Fml Bdd sat_ex nil cns Sentence)
open LogicUnity.CrossRepo.WeakBase.Gtz hiding need need_ex needT fn_need need_def need_ax need_or need_and need_exi need_all need_ind need_cut Der DerT derT_zero der_ex' sig_der der_iff der_ax der_or der_and der_ex der_all der_ind der_cut der_cases
open LogicUnity.CrossRepo.WeakBase.Unprov (cF bnd ins_bnd ins_cF fm_cF tm_bnd go gc cS ng_ng_cF)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The formula Λ -/

/-- **Λ(y,x)**: y and x are notations below K and y is before x; y is the variable 0, x the variable 1. -/
@[irreducible] noncomputable def lam : Fml Syn.Tm 2 0 := pLam.pos.θ.ex
theorem lam_shape : ∃ θ : Fml Syn.Tm 3 0, Bdd θ ∧ lam = θ.ex := ⟨_, pLam.pos.b, by rw [lam]⟩
theorem ar_lam : Gtz.Ar lam = true := by rw [lam]; exact (Fnf.Pit.ar_bdd pLam.pos.b rfl :)
theorem sat_lam (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Syn.Sat lam v V ↔ Lam (v 0) (v 1) := by rw [lam]; exact sat_ex.trans (pLam.pos.sat 𝔐 v V).symm

variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

/-- The code of Λ with both places open. -/
@[irreducible] noncomputable def LC : 𝔐.N := cF (k := 0) (![bnd 1, bnd 0] : Fin 2 → ℕ → 𝔐.N) 2 lam
/-- **The code of Λ(y,t)**, y open. -/
@[irreducible] noncomputable def lc (t : 𝔐.N) : 𝔐.N := ins t 1 LC
/-- **The code of ∀y(Λ(y,t) → A(y)).** -/
@[irreducible] noncomputable def hyp (A t : 𝔐.N) : 𝔐.N := Al (Or' (ng (lc t)) A)
theorem fn_lc : Fn fun v : Fin 1 → 𝔐.N => lc (v 0) := by unfold lc; exact fn_ins.app3 (.var 0) (.const _) (.const _)
theorem fn_hyp : Fn fun v : Fin 2 → 𝔐.N => hyp (v 0) (v 1) := by unfold hyp; gdd [fn_lc.app1, fn_ng.app1]
theorem L1 : (L 1 : 𝔐.N) = 1 := by simp [L]
theorem lc_both (t : 𝔐.N) : lc t = go (cns t nil) lam ∧ ins t 1 (ng (LC : 𝔐.N)) = ng (go (cns t nil) lam) := by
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
abbrev dTi (A a t d : 𝔐.N) : 𝔐.N := dn 7 A a t d 0

'''
tail='''
/-! ### PAT is a part -/

theorem need_pat (d : 𝔐.N) : Gtz.Der d → need d = Gtz.need d := by
  refine strong1 (R := fun d => Gtz.Der d → need d = Gtz.need d) (by gdd [Gtz.sig_der.ap1, fn_need.app1, Gtz.fn_need.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gtz.derT_zero (Gtz.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rcases Gtz.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [need_ax, Gtz.need_ax]
  · have i := i4 (Gtz.der_or.mp h).2.2; rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [i]
  · have i := i4 (Gtz.der_and.mp h).2.1; have k := i5 (Gtz.der_and.mp h).2.2; rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [i, k]
  · have i := i4 (Gtz.der_ex.mp h).2.2; rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [i]
  · have i := i4 (Gtz.der_all.mp h).2.1; rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [i]
  · have i := i4 (Gtz.der_ind.mp h).2.2.1; have k := i5 (Gtz.der_ind.mp h).2.2.2.1; rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [i, k]
  · have i := i4 (Gtz.der_cut.mp h).2.1; have k := i5 (Gtz.der_cut.mp h).2.2; rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [i, k]
/-- **A derivation of PAT is a derivation of the system with TI**, with the same end sequent (`need_pat`). -/
theorem der_pat (d : 𝔐.N) : Gtz.Der d → Der d := by
  refine strong1 (R := fun d => Gtz.Der d → Der d) (by gdd [Gtz.sig_der.ap1, sig_der.ap1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gtz.derT_zero (Gtz.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rcases Gtz.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · exact der_ax.mpr (Gtz.der_ax.mp h)
  · have g := Gtz.der_or.mp h; exact der_or.mpr ⟨g.1, g.2.1, i4 g.2.2⟩
  · have g := Gtz.der_and.mp h; exact der_and.mpr ⟨g.1, i4 g.2.1, i5 g.2.2⟩
  · have g := Gtz.der_ex.mp h; exact der_ex.mpr ⟨g.1, g.2.1, i4 g.2.2⟩
  · have g := Gtz.der_all.mp h; refine der_all.mpr ⟨g.1, i4 g.2.1, ?_⟩; rw [need_pat _ g.2.1]; exact g.2.2
  · have g := Gtz.der_ind.mp h; refine der_ind.mpr ⟨g.1, g.2.1, i4 g.2.2.1, i5 g.2.2.2.1, ?_⟩; rw [need_pat _ g.2.2.2.1]; exact g.2.2.2.2
  · have g := Gtz.der_cut.mp h; exact der_cut.mpr ⟨g.1, i4 g.2.1, i5 g.2.2⟩
end LogicUnity.CrossRepo.WeakBase.Sep
#print axioms LogicUnity.CrossRepo.WeakBase.Sep.der_pat
'''
import re
s=re.sub(r'(?<![\w.`])(rem|ins|fn_ins|fn_rem|mem_rem)(?![\w])',r'Gtz.\1',s)
head=re.sub(r'(?<![\w.`])(ins|fn_ins)(?![\w])',r'Gtz.\1',head)
open(R+'lanes/main/agents-2026-12-23/separation-lean/scratch/RoadWeakBaseSepDrv.lean','w').write(head.replace('RoadWeakBaseSepOrd\n','RoadWeakBaseSepOrd\n')+s+tail)
