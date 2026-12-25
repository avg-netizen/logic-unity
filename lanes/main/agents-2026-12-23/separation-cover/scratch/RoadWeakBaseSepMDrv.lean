import LogicUnity.CrossRepo.RoadWeakBaseUnprovCode
import RoadWeakBaseSepMOrd
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# Over the system M in place of the canonical codes. WEAK BASE, transfinite induction below K, part 2: the system PAT with the rule of transfinite induction along N₀, and its derivations as codes, in every model of RCA₀

Made from `RoadWeakBaseSepDrv` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portm.py); N, N₀ stand here for N(M), N₀(M).

The terms, the formulas, the axioms and the rules 0 to 6 are those of `RoadWeakBaseGtzDrv`, with the same codes. One rule is new.
* `lam`: Λ(y,x), "y and x are notations below K and y is before x", a formula ∃z θ, θ bounded, without set variables; y is the variable 0, x the variable 1. `sat_lam`: its meaning in each model of RCA₀.
* `lc t`: the code of Λ(y,t), y bound outside; **`lc_eq`: it is `go` of `lam`**. `hyp A t`: the code of ∀y(Λ(y,t) → A(y)).
* **`dTi A a t d`**, the rule TI: from Γ, ¬∀y(Λ(y,a) → A(y)), A(a), where a is new, to Γ, A(t).
* `need`, `Der`: the end sequent and the derivations; `need_ti`, `der_ti`, `der_cases`, and the clauses of `RoadWeakBaseGtzDrv` for the others.
* **`der_pat`, `need_pat`**: a derivation of PAT is a derivation of this system, the same number with the same end sequent.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep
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

variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

/-- The code of Λ with both places open. -/
@[irreducible] noncomputable def LC : 𝔐.N := cF (k := 0) (![bnd 1, bnd 0] : Fin 2 → ℕ → 𝔐.N) 2 lam
/-- **The code of Λ(y,t)**, y open. -/
@[irreducible] noncomputable def lc (t : 𝔐.N) : 𝔐.N := Gtz.ins t 1 LC
/-- **The code of ∀y(Λ(y,t) → A(y)).** -/
@[irreducible] noncomputable def hyp (A t : 𝔐.N) : 𝔐.N := Al (Or' (ng (lc t)) A)
theorem fn_lc : Fn fun v : Fin 1 → 𝔐.N => lc (v 0) := by unfold lc; exact Gtz.fn_ins.app3 (.var 0) (.const _) (.const _)
theorem fn_hyp : Fn fun v : Fin 2 → 𝔐.N => hyp (v 0) (v 1) := by unfold hyp; gdd [fn_lc.app1, fn_ng.app1]
theorem L1 : (L 1 : 𝔐.N) = 1 := by simp [L]
theorem lc_both (t : 𝔐.N) : lc t = go (cns t nil) lam ∧ Gtz.ins t 1 (ng (LC : 𝔐.N)) = ng (go (cns t nil) lam) := by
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

/-! ### The end sequent -/

/-- One step of `need`: N is the end sequent of the premises. -/
noncomputable def needT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then axl (q1 x) (q2 x) (q3 x) (q4 x) (q5 x)
  else if hd x = L 1 then cons (Or' (q2 x) (q3 x)) (Gtz.rem (if q1 x = 0 then q2 x else q3 x) (N (q4 x)))
  else if hd x = L 2 then cons (An (q1 x) (q2 x)) (app (Gtz.rem (q1 x) (N (q4 x))) (Gtz.rem (q2 x) (N (q5 x))))
  else if hd x = L 3 then cons (Ex' (q1 x)) (Gtz.rem (Gtz.ins (q2 x) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 4 then cons (Al (q1 x)) (Gtz.rem (Gtz.ins (fv (q2 x)) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 5 then cons (Gtz.ins (q3 x) 0 (q1 x)) (app (Gtz.rem (Gtz.ins (cst 0) 0 (q1 x)) (N (q4 x))) (Gtz.rem (ng (Gtz.ins (fv (q2 x)) 0 (q1 x))) (Gtz.rem (Gtz.ins (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x)))))
  else if hd x = L 6 then app (Gtz.rem (q1 x) (N (q4 x))) (Gtz.rem (ng (q1 x)) (N (q5 x)))
  else if hd x = L 7 then cons (Gtz.ins (q3 x) 0 (q1 x)) (Gtz.rem (ng (hyp (q1 x) (fv (q2 x)))) (Gtz.rem (Gtz.ins (fv (q2 x)) 0 (q1 x)) (N (q4 x))))
  else 0
theorem need_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = needT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => needT (fun y => ent s y) x) (by unfold needT; ddd [Fn.axl, Gtz.fn_rem.app2, fn_app.app2, Gtz.fn_ins.app3, fn_ng.app1, fn_hyp.app2])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold needT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The end sequent of d**, as a list of formulas. -/
noncomputable def need (d : 𝔐.N) : 𝔐.N := need_ex.choose d
theorem fn_need : Fn fun v : Fin 1 → 𝔐.N => need (v 0) := need_ex.choose_spec.1
theorem need_def {x : 𝔐.N} (x0 : x ≠ 0) : need x = needT need x := need_ex.choose_spec.2 x x0
section
variable {X i j s t u v a A B C d e : 𝔐.N}
theorem need_ax : need (dAx j s t u v) = axl j s t u v := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
/-- **The end sequent at each node**: the principal formula, and the end sequents of the premises without the formulas that are used up. -/
theorem need_or : Mem X (need (dOr i A B d)) ↔ X = Or' A B ∨ Mem X (need d) ∧ X ≠ open Classical in if i = 0 then A else B := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_and : Mem X (need (dAnd A B d e)) ↔ X = An A B ∨ Mem X (need d) ∧ X ≠ A ∨ Mem X (need e) ∧ X ≠ B := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_exi : Mem X (need (dEx A t d)) ↔ X = Ex' A ∨ Mem X (need d) ∧ X ≠ Gtz.ins t 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_all : Mem X (need (dAl A a d)) ↔ X = Al A ∨ Mem X (need d) ∧ X ≠ Gtz.ins (fv a) 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_ind : Mem X (need (dInd A a t d e)) ↔ X = Gtz.ins t 0 A ∨ Mem X (need d) ∧ X ≠ Gtz.ins (cst 0) 0 A ∨ Mem X (need e) ∧ X ≠ ng (Gtz.ins (fv a) 0 A) ∧ X ≠ Gtz.ins (Sc (fv a)) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ Gtz.ins (Sc (fv a)) 0 A), -ne_eq]
/-- **The rule TI**: from ¬∀y(Λ(y,a) → A(y)), A(a) to A(t). -/
theorem need_ti : Mem X (need (dTi A a t d)) ↔ X = Gtz.ins t 0 A ∨ Mem X (need d) ∧ X ≠ ng (hyp A (fv a)) ∧ X ≠ Gtz.ins (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ Gtz.ins (fv a) 0 A), -ne_eq]
theorem need_cut : Mem X (need (dCut C d e)) ↔ Mem X (need d) ∧ X ≠ C ∨ Mem X (need e) ∧ X ≠ ng C := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
end

/-! ### Derivations -/

/-- One step of `Der`: D says it of the premises. -/
def DerT (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Al (q1 x)) ∧ D (q4 x) ∧ Fresh (q2 x) (q1 x) (Gtz.rem (Gtz.ins (fv (q2 x)) 0 (q1 x)) (need (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    Fresh (q2 x) (q1 x) (Gtz.rem (ng (Gtz.ins (fv (q2 x)) 0 (q1 x))) (Gtz.rem (Gtz.ins (Sc (fv (q2 x))) 0 (q1 x)) (need (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q4 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ Fresh (q2 x) (q1 x) (Gtz.rem (ng (hyp (q1 x) (fv (q2 x)))) (Gtz.rem (Gtz.ins (fv (q2 x)) 0 (q1 x)) (need (q4 x)))))
theorem derT_zero {D : 𝔐.N → Prop} : ¬ DerT D 0 := by simp [DerT]
theorem der_ex' : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ DerT R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => DerT (fun y => ent s (pair 0 (pair 0 y)) = 1) x)
    (by unfold DerT Ix; ddd [sig_tm.ap2, sig_fm.ap2, sig_fresh.ap3, Gtz.fn_rem.app2, fn_need.app1, Gtz.fn_ins.app3, fn_ng.app1, fn_hyp.app2])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; exact iff_of_false derT_zero derT_zero
  unfold DerT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **d is a derivation of PAT with the rule TI.** -/
def Der (d : 𝔐.N) : Prop := der_ex'.choose d
theorem sig_der : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Der (v 0) := der_ex'.choose_spec.1
theorem der_iff {d : 𝔐.N} : Der d ↔ DerT Der d := der_ex'.choose_spec.2 d

section
variable {i j s t u v a A B C d e : 𝔐.N}
/-- **What `Der` says at each node.** An axiom: a number of an axiom, and four terms without bound variables. -/
theorem der_ax : Der (dAx j s t u v) ↔ Ix j ∧ Tm 0 s ∧ Tm 0 t ∧ Tm 0 u ∧ Tm 0 v := by rw [der_iff]; simp [DerT]
theorem der_or : Der (dOr i A B d) ↔ (i = 0 ∨ i = 1) ∧ Fm 0 (Or' A B) ∧ Der d := by rw [der_iff]; simp [DerT, -fm_Or]
theorem der_and : Der (dAnd A B d e) ↔ Fm 0 (An A B) ∧ Der d ∧ Der e := by rw [der_iff]; simp [DerT, -fm_An]
theorem der_ex : Der (dEx A t d) ↔ Fm 0 (Ex' A) ∧ Tm 0 t ∧ Der d := by rw [der_iff]; simp [DerT, -fm_Ex]
/-- ∀: the variable a occurs neither in A nor in the end sequent of the premise without A(a). -/
theorem der_all : Der (dAl A a d) ↔ Fm 0 (Al A) ∧ Der d ∧ ¬ Oc a A ∧ ∀ X, Mem X (need d) → X ≠ Gtz.ins (fv a) 0 A → ¬ Oc a X := by
  rw [der_iff]; simp [DerT, -fm_Al, fresh_iff, -ne_eq]
/-- Induction: the variable a occurs neither in A nor in the end sequent of the second premise without ¬A(a), A(Sa). -/
theorem der_ind : Der (dInd A a t d e) ↔ Fm 1 A ∧ Tm 0 t ∧ Der d ∧ Der e ∧ ¬ Oc a A ∧ ∀ X, Mem X (need e) → X ≠ ng (Gtz.ins (fv a) 0 A) → X ≠ Gtz.ins (Sc (fv a)) 0 A → ¬ Oc a X := by
  rw [der_iff]; simp only [DerT, fresh_iff, Gtz.mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
theorem der_cut : Der (dCut C d e) ↔ Fm 0 C ∧ Der d ∧ Der e := by rw [der_iff]; simp [DerT]
/-- TI: the variable a occurs neither in A nor in the end sequent of the premise without ¬∀y(Λ(y,a) → A(y)), A(a). -/
theorem der_ti : Der (dTi A a t d) ↔ Fm 1 A ∧ Tm 0 t ∧ Der d ∧ ¬ Oc a A ∧ ∀ X, Mem X (need d) → X ≠ ng (hyp A (fv a)) → X ≠ Gtz.ins (fv a) 0 A → ¬ Oc a X := by
  rw [der_iff]; simp only [DerT, fresh_iff, Gtz.mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
/-- **There are no other derivations.** -/
theorem der_cases (h : Der d) : (∃ j s t u v, d = dAx j s t u v) ∨ (∃ i A B e, d = dOr i A B e) ∨ (∃ A B e f, d = dAnd A B e f) ∨ (∃ A t e, d = dEx A t e) ∨ (∃ A a e, d = dAl A a e) ∨
    (∃ A a t e f, d = dInd A a t e f) ∨ (∃ C e f, d = dCut C e f) ∨ ∃ A a t e, d = dTi A a t e := by
  rcases der_iff.mp h with h | h | h | h | h | h | h | h
  exacts [.inl ⟨_, _, _, _, _, h.1⟩, .inr (.inl ⟨_, _, _, _, h.1⟩), .inr (.inr (.inl ⟨_, _, _, _, h.1⟩)), .inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))), .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h.1⟩))))), .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h.1⟩))))))]
end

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
end LogicUnity.CrossRepo.WeakBase.MSep
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.der_pat
