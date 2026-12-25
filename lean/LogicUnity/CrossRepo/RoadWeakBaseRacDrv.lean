import LogicUnity.CrossRepo.RoadWeakBaseRacFml
import LogicUnity.CrossRepo.RoadWeakBaseGtsDrv

/-!
# WEAK BASE: the system S + TI and its derivations as codes, in every model of RCA₀

The system S of `RoadWeakBaseGtsDrv` (number and set variables, comprehension for formulas without quantifiers over sets, induction for all formulas) in the language with s ≺ t, and two more rules. The names are the same, in the
namespace `Ram`.
* **`dTi A a t N d`: transfinite induction up to N.** From ¬∀y(y ≺ a → A(y)), A(a) to ¬ t ≺ N, A(t). **A is any formula, also with quantifiers over sets; N is any notation (a canonical code)** (`Kn N`), fixed in the rule.
* `dVx G`: the sequent G of the list V is an axiom. `Der V d`: d is a derivation with the axioms V. `Val V`: under each assignment, each sequent of V has a true equation or inequation. This is the place for the axioms on χ
  (the recursion clauses of the comparison) and on the constants; none are fixed here.
* `need_ti`, `need_vx`, `der_ti`, `der_vx`, `der_cases`: the clauses.
* **Not here**: that no contradiction can be derived. The notations that this reduction needs are in `RoadWeakBaseRacSum` (`tiJ`, `tiW`).

**Missing here**: a list V that fixes ≺ on the codes. `Val V` allows any list of valid sequents, but no list with the clauses that define the order of the code strings is given, so nothing is claimed for a system with a defined ≺, and there is no
sentence of second-order arithmetic. The system with such clauses is `RoadWeakBaseRas*`: there N is a sum of the comparator (`Vn`), not a code string.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rac
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The nodes -/

/-- The axiom number j with the terms s, t, u, v. -/
abbrev dAx (j s t u v : 𝔐.N) : 𝔐.N := dn 0 j s t u v
/-- ∨: from A (i = 0) or from B (i = 1) to A ∨ B. -/
abbrev dOr (i A B d : 𝔐.N) : 𝔐.N := dn 1 i A B d 0
/-- ∧: from A and B to A ∧ B. -/
abbrev dAnd (A B d e : 𝔐.N) : 𝔐.N := dn 2 A B 0 d e
/-- ∃: from A(t) to ∃xA. -/
abbrev dEx (A t d : 𝔐.N) : 𝔐.N := dn 3 A t 0 d 0
/-- ∀: from A(a) to ∀xA. -/
abbrev dAl (A a d : 𝔐.N) : 𝔐.N := dn 4 A a 0 d 0
/-- Induction: from A(0) and from ¬A(a), A(Sa) to A(t). -/
abbrev dInd (A a t d e : 𝔐.N) : 𝔐.N := dn 5 A a t d e
/-- The cut: from C and from ¬C. -/
abbrev dCut (C d e : 𝔐.N) : 𝔐.N := dn 6 C 0 0 d e
/-- The axiom s ≠ t, s ∉ X, t ∈ X. -/
abbrev dXs (s t X : 𝔐.N) : 𝔐.N := dn 7 s t X 0 0
/-- From A(t) to t ∈ {x : A}, and from ¬A(t) to t ∉ {x : A}. -/
abbrev dMe (A t d : 𝔐.N) : 𝔐.N := dn 8 A t 0 d 0
abbrev dNm (A t d : 𝔐.N) : 𝔐.N := dn 9 A t 0 d 0
/-- ∃ for sets: from F(T) to ∃X F. -/
abbrev dEs (F T d : 𝔐.N) : 𝔐.N := dn 10 F T 0 d 0
/-- ∀ for sets: from F(Y) to ∀X F; a is the number of the variable Y. -/
abbrev dAs (F a d : 𝔐.N) : 𝔐.N := dn 11 F a 0 d 0
/-- **Transfinite induction up to the notation N**: from ¬∀y(y ≺ a → A(y)), A(a) to ¬ t ≺ N, A(t). -/
abbrev dTi (A a t N d : 𝔐.N) : 𝔐.N := dn 12 A a t d N
/-- An axiom from the list V. -/
abbrev dVx (G : 𝔐.N) : 𝔐.N := dn 13 G 0 0 0 0
/-- **The formula ∀y(y ≺ s → A(y))**, for a formula A with the loose variable 0 and a term s without loose variables. -/
abbrev Pb (A s : 𝔐.N) : 𝔐.N := Al (Or' (Nt' (bv 0) s) A)

/-! ### The end sequent -/

/-- The axiom for sets, as a list. -/
def xsl (s t X : 𝔐.N) : 𝔐.N := cons (Ne' s t) (cons (Nl s X) (cons (El t X) 0))
/-- One step of `need`: N is the end sequent of the premises. -/
noncomputable def needT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then axl (q1 x) (q2 x) (q3 x) (q4 x) (q5 x)
  else if hd x = L 1 then cons (Or' (q2 x) (q3 x)) (Gtz.rem (if q1 x = 0 then q2 x else q3 x) (N (q4 x)))
  else if hd x = L 2 then cons (An (q1 x) (q2 x)) (app (Gtz.rem (q1 x) (N (q4 x))) (Gtz.rem (q2 x) (N (q5 x))))
  else if hd x = L 3 then cons (Ex' (q1 x)) (Gtz.rem (ins false (q2 x) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 4 then cons (Al (q1 x)) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 5 then cons (ins false (q3 x) 0 (q1 x)) (app (Gtz.rem (ins false (cst 0) 0 (q1 x)) (N (q4 x))) (Gtz.rem (ng (ins false (fv (q2 x)) 0 (q1 x))) (Gtz.rem (ins false (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x)))))
  else if hd x = L 6 then app (Gtz.rem (q1 x) (N (q4 x))) (Gtz.rem (ng (q1 x)) (N (q5 x)))
  else if hd x = L 7 then xsl (q1 x) (q2 x) (q3 x)
  else if hd x = L 8 then cons (El (q2 x) (Cm (q1 x))) (Gtz.rem (ins false (q2 x) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 9 then cons (Nl (q2 x) (Cm (q1 x))) (Gtz.rem (ng (ins false (q2 x) 0 (q1 x))) (N (q4 x)))
  else if hd x = L 10 then cons (Es (q1 x)) (Gtz.rem (ins true (q2 x) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 11 then cons (As (q1 x)) (Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 12 then cons (Nt' (q3 x) (cst (q5 x))) (cons (ins false (q3 x) 0 (q1 x)) (Gtz.rem (ng (Pb (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x)))))
  else if hd x = L 13 then q1 x
  else 0
theorem need_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = needT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => needT (fun y => ent s y) x) (by unfold needT xsl; ddd [Fn.axl, Gtz.fn_rem.app2, fn_app.app2, (fn_ins _).app3, fn_ng.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold needT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The end sequent of d**, as a list of formulas. -/
noncomputable def need (d : 𝔐.N) : 𝔐.N := need_ex.choose d
theorem fn_need : Fn fun v : Fin 1 → 𝔐.N => need (v 0) := need_ex.choose_spec.1
theorem need_def {x : 𝔐.N} (x0 : x ≠ 0) : need x = needT need x := need_ex.choose_spec.2 x x0
section
variable {X Y i j s t u v a A B C F T d e : 𝔐.N}
theorem need_ax : need (dAx j s t u v) = axl j s t u v := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
/-- **The end sequent at each node**: the principal formula, and the end sequents of the premises without the formulas that are used up. -/
theorem need_or : Mem X (need (dOr i A B d)) ↔ X = Or' A B ∨ Mem X (need d) ∧ X ≠ open Classical in if i = 0 then A else B := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_and : Mem X (need (dAnd A B d e)) ↔ X = An A B ∨ Mem X (need d) ∧ X ≠ A ∨ Mem X (need e) ∧ X ≠ B := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_exi : Mem X (need (dEx A t d)) ↔ X = Ex' A ∨ Mem X (need d) ∧ X ≠ ins false t 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_all : Mem X (need (dAl A a d)) ↔ X = Al A ∨ Mem X (need d) ∧ X ≠ ins false (fv a) 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_ind : Mem X (need (dInd A a t d e)) ↔ X = ins false t 0 A ∨ Mem X (need d) ∧ X ≠ ins false (cst 0) 0 A ∨ Mem X (need e) ∧ X ≠ ng (ins false (fv a) 0 A) ∧ X ≠ ins false (Sc (fv a)) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins false (Sc (fv a)) 0 A), -ne_eq]
theorem need_cut : Mem X (need (dCut C d e)) ↔ Mem X (need d) ∧ X ≠ C ∨ Mem X (need e) ∧ X ≠ ng C := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_xs : Mem X (need (dXs s t Y)) ↔ X = Ne' s t ∨ X = Nl s Y ∨ X = El t Y := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [xsl]
theorem need_me : Mem X (need (dMe A t d)) ↔ X = El t (Cm A) ∨ Mem X (need d) ∧ X ≠ ins false t 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_nm : Mem X (need (dNm A t d)) ↔ X = Nl t (Cm A) ∨ Mem X (need d) ∧ X ≠ ng (ins false t 0 A) := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_es : Mem X (need (dEs F T d)) ↔ X = Es F ∨ Mem X (need d) ∧ X ≠ ins true T 0 F := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_as : Mem X (need (dAs F a d)) ↔ X = As F ∨ Mem X (need d) ∧ X ≠ ins true (fX a) 0 F := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_ti {N : 𝔐.N} : Mem X (need (dTi A a t N d)) ↔ X = Nt' t (cst N) ∨ X = ins false t 0 A ∨ Mem X (need d) ∧ X ≠ ng (Pb A (fv a)) ∧ X ≠ ins false (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins false (fv a) 0 A), -ne_eq]
theorem need_vx {G : 𝔐.N} : need (dVx G) = G := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
end

/-! ### Derivations -/

/-- **The variable with the code a (`fv i` or `fX i`) occurs neither in A nor in a formula of the list l.** -/
def Fresh (a A l : 𝔐.N) : Prop := ¬ Oc a A ∧ ∀ X, X < l → Mem X l → ¬ Oc a X
theorem fresh_iff {a A l : 𝔐.N} : Fresh a A l ↔ ¬ Oc a A ∧ ∀ X, Mem X l → ¬ Oc a X := and_congr_right fun _ => ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
theorem sig_fresh : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Fresh (v 0) (v 1) (v 2) := by unfold Fresh; gdd [sig_oc.ap2, sig_mem.ap2]

/-- One step of `Der`: D says it of the premises. -/
def DerT (V : 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Al (q1 x)) ∧ D (q4 x) ∧ Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (need (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (ins false (fv (q2 x)) 0 (q1 x))) (Gtz.rem (ins false (Sc (fv (q2 x))) 0 (q1 x)) (need (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dXs (q1 x) (q2 x) (q3 x) ∧ Tm 0 (q1 x) ∧ Tm 0 (q2 x) ∧ St 0 0 (q3 x)) ∨
  (x = dMe (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (El (q2 x) (Cm (q1 x))) ∧ D (q4 x)) ∨
  (x = dNm (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Nl (q2 x) (Cm (q1 x))) ∧ D (q4 x)) ∨
  (x = dEs (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Es (q1 x)) ∧ St 0 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAs (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (As (q1 x)) ∧ D (q4 x) ∧ Fresh (fX (q2 x)) (q1 x) (Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (need (q4 x)))) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q5 x) (q4 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ Kn (q5 x) ∧ D (q4 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (Pb (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (need (q4 x))))) ∨
  (x = dVx (q1 x) ∧ Mem (q1 x) V)
theorem derT_zero {V : 𝔐.N} {D : 𝔐.N → Prop} : ¬ DerT V D 0 := by simp [DerT]
theorem der_ex' : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ V x, R V x ↔ DerT V (R V) x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun V _ x s => DerT V (fun y => ent s (pair V (pair 0 y)) = 1) x)
    (by unfold DerT Ix; ddd [sig_tm.ap2, (sig_w _).ap3, (sig_sw _).ap3, sig_fresh.ap3, sig_kn.ap1, sig_mem.ap2, Gtz.fn_rem.app2, fn_need.app1, (fn_ins _).app3, fn_ng.app1])
  refine ⟨fun V x => R V 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun V x => ?_⟩
  obtain ⟨s, h, val⟩ := e V 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; exact iff_of_false derT_zero derT_zero
  unfold DerT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **d is a derivation of S + TI with the sequents of the list V as further axioms.** -/
def Der (V d : 𝔐.N) : Prop := der_ex'.choose V d
theorem sig_der : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Der (v 0) (v 1) := der_ex'.choose_spec.1
theorem der_iff {V d : 𝔐.N} : Der V d ↔ DerT V (Der V) d := der_ex'.choose_spec.2 V d
/-- **V is a list of valid sequents**: under each assignment some formula of the sequent is a true equation or inequation. -/
def Val (V : 𝔐.N) : Prop := ∀ G, Mem G V → ∀ ρ, ∃ X, Mem X G ∧ Tru (ev ρ X)

section
variable {V i j s t u v a A B C F T X d e : 𝔐.N}
/-- **What `Der` says at each node.** An axiom: a number of an axiom, and four terms without bound variables. -/
theorem der_ax : Der V (dAx j s t u v) ↔ Ix j ∧ Tm 0 s ∧ Tm 0 t ∧ Tm 0 u ∧ Tm 0 v := by rw [der_iff]; simp [DerT]
theorem der_or : Der V (dOr i A B d) ↔ (i = 0 ∨ i = 1) ∧ Fm 0 0 (Or' A B) ∧ Der V d := by rw [der_iff]; simp [DerT, -w_Or]
theorem der_and : Der V (dAnd A B d e) ↔ Fm 0 0 (An A B) ∧ Der V d ∧ Der V e := by rw [der_iff]; simp [DerT, -w_An]
theorem der_ex : Der V (dEx A t d) ↔ Fm 0 0 (Ex' A) ∧ Tm 0 t ∧ Der V d := by rw [der_iff]; simp [DerT, -w_Ex]
/-- ∀: the variable a occurs neither in A nor in the end sequent of the premise without A(a). -/
theorem der_all : Der V (dAl A a d) ↔ Fm 0 0 (Al A) ∧ Der V d ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need d) → X ≠ ins false (fv a) 0 A → ¬ Oc (fv a) X := by
  rw [der_iff]; simp [DerT, -w_Al, fresh_iff, -ne_eq]
/-- **Induction, for every formula A of S with one loose number variable**: the variable a occurs neither in A nor in the end sequent of the second premise without ¬A(a), A(Sa). -/
theorem der_ind : Der V (dInd A a t d e) ↔ Fm 1 0 A ∧ Tm 0 t ∧ Der V d ∧ Der V e ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need e) → X ≠ ng (ins false (fv a) 0 A) → X ≠ ins false (Sc (fv a)) 0 A → ¬ Oc (fv a) X := by
  rw [der_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
theorem der_cut : Der V (dCut C d e) ↔ Fm 0 0 C ∧ Der V d ∧ Der V e := by rw [der_iff]; simp [DerT]
theorem der_xs : Der V (dXs s t X) ↔ Tm 0 s ∧ Tm 0 t ∧ St 0 0 X := by rw [der_iff]; simp [DerT]
theorem der_me : Der V (dMe A t d) ↔ Fm 0 0 (El t (Cm A)) ∧ Der V d := by rw [der_iff]; simp [DerT, -w_El]
theorem der_nm : Der V (dNm A t d) ↔ Fm 0 0 (Nl t (Cm A)) ∧ Der V d := by rw [der_iff]; simp [DerT, -w_Nl]
/-- **∃ for sets: T is a set variable or {x : A}, A without quantifiers over sets.** -/
theorem der_es : Der V (dEs F T d) ↔ Fm 0 0 (Es F) ∧ St 0 0 T ∧ Der V d := by rw [der_iff]; simp [DerT, -w_Es]
/-- ∀ for sets: the variable a occurs neither in F nor in the end sequent of the premise without F(a). -/
theorem der_as : Der V (dAs F a d) ↔ Fm 0 0 (As F) ∧ Der V d ∧ ¬ Oc (fX a) F ∧ ∀ X, Mem X (need d) → X ≠ ins true (fX a) 0 F → ¬ Oc (fX a) X := by
  rw [der_iff]; simp [DerT, -w_As, fresh_iff, -ne_eq]
/-- **Transfinite induction, for every formula A with one loose number variable, and for each notation N (a canonical code)**: the variable a occurs neither in A nor in the rest of the end sequent. -/
theorem der_ti {N : 𝔐.N} : Der V (dTi A a t N d) ↔ Fm 1 0 A ∧ Tm 0 t ∧ Kn N ∧ Der V d ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need d) → X ≠ ng (Pb A (fv a)) → X ≠ ins false (fv a) 0 A → ¬ Oc (fv a) X := by
  rw [der_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
theorem der_vx {G : 𝔐.N} : Der V (dVx G) ↔ Mem G V := by rw [der_iff]; simp [DerT]
/-- **There are no other derivations.** -/
theorem der_cases (h : Der V d) : (∃ j s t u v, d = dAx j s t u v) ∨ (∃ i A B e, d = dOr i A B e) ∨ (∃ A B e f, d = dAnd A B e f) ∨ (∃ A t e, d = dEx A t e) ∨ (∃ A a e, d = dAl A a e) ∨
    (∃ A a t e f, d = dInd A a t e f) ∨ (∃ C e f, d = dCut C e f) ∨ (∃ s t X, d = dXs s t X) ∨ (∃ A t e, d = dMe A t e) ∨ (∃ A t e, d = dNm A t e) ∨ (∃ F T e, d = dEs F T e) ∨ (∃ F a e, d = dAs F a e) ∨ (∃ A a t N e, d = dTi A a t N e) ∨ ∃ G, d = dVx G := by
  rcases der_iff.mp h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [.inl ⟨_, _, _, _, _, h.1⟩,
    .inr (.inl ⟨_, _, _, _, h.1⟩),
    .inr (.inr (.inl ⟨_, _, _, _, h.1⟩)),
    .inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))),
    .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h.1⟩))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h.1⟩)))))))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, h.1⟩))))))))))))]
end
end LogicUnity.CrossRepo.WeakBase.Rac
