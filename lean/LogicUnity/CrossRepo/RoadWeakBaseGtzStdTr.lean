import LogicUnity.CrossRepo.RoadWeakBaseGtzStdRef
import LogicUnity.CrossRepo.RoadWeakBaseGtzDrv

/-!
# WEAK BASE, PAT: the formulas of the usual Peano arithmetic as codes of PAT

`UsualPa` has mathlib's formulas: signs ⊥, =, →, ∀, free variables are numbers, bound variables are counted from outside. PAT counts them from inside and has =, ≠, ∧, ∨, ∀, ∃.

* `tT`, `tF`: the translation of terms and formulas. ⊥ ↦ 0 ≠ 0, A → B ↦ ¬A ∨ B, ∀ ↦ ∀. A variable is given by an environment: for each number k of quantifiers passed, a code. `lv l`: the variable bound by quantifier number l.
* `ins_tF`: a term in place of the outermost open variable, on codes. `tF_subst`, `tF_relabel`, `tF_toFormula`: mathlib's operations.
* `co`, `op`, `cl`: the code of a formula; of A(x) with x open; of A(c) for a code c. **`co_inst`, `op_next`, `ins_op`**: these agree with `inst` and `next` of `UsualPa`.
* `fm_tF`, `oc_tF`, `ng_ng_tF`: codes are formulas of PAT, only free variables occur, ¬¬A = A.

Everything in every model of RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open FirstOrder FirstOrder.Language
open LogicUnity.CrossRepo.UsualPa (LA Form Form1)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {α β : Type}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### `ins` and `Oc` at each sign -/

section
variable (s k n A B F : 𝔐.N)
@[simp] theorem ins_cst : ins s k (cst n) = cst n := by rw [ins_lf (nd_ne _ _ _) (by simp), insG, if_neg (by simp)]
@[simp] theorem ins_fv : ins s k (fv n) = fv n := by rw [ins_lf (nd_ne _ _ _) (by simp), insG, if_neg (by simp)]
theorem ins_bv_same : ins s k (bv k) = s := by rw [ins_lf (nd_ne _ _ _) (by simp), insG, if_pos (by simp)]
theorem ins_bv_other (h : n ≠ k) : ins s k (bv n) = bv n := by rw [ins_lf (nd_ne _ _ _) (by simp), insG, if_neg (by simpa using h)]
@[simp] theorem ins_Sc : ins s k (Sc A) = Sc (ins s k A) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Ad : ins s k (Ad A B) = Ad (ins s k A) (ins s k B) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Mu : ins s k (Mu A B) = Mu (ins s k A) (ins s k B) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Eq : ins s k (Eq' A B) = Eq' (ins s k A) (ins s k B) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Ne : ins s k (Ne' A B) = Ne' (ins s k A) (ins s k B) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_An : ins s k (An A B) = An (ins s k A) (ins s k B) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Or : ins s k (Or' A B) = Or' (ins s k A) (ins s k B) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Al : ins s k (Al F) = Al (ins s (k + 1) F) := by rw [ins_qu (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem ins_Ex : ins s k (Ex' F) = Ex' (ins s (k + 1) F) := by rw [ins_qu (nd_ne _ _ _) (by simp)]; simp
end
section
variable (a n A B F : 𝔐.N)
@[simp] theorem oc_zero : ¬ Oc a (0 : 𝔐.N) := fun h => (oc_iff.mp h).1 rfl
@[simp] theorem oc_cst : ¬ Oc a (cst n) := by rw [oc_iff]; simp
@[simp] theorem oc_fv : Oc a (fv n) ↔ n = a := by rw [oc_iff]; simp
@[simp] theorem oc_bv : ¬ Oc a (bv n) := by rw [oc_iff]; simp
@[simp] theorem oc_Sc : Oc a (Sc A) ↔ Oc a A := by rw [oc_iff]; simp
@[simp] theorem oc_Ad : Oc a (Ad A B) ↔ Oc a A ∨ Oc a B := by rw [oc_iff]; simp
@[simp] theorem oc_Mu : Oc a (Mu A B) ↔ Oc a A ∨ Oc a B := by rw [oc_iff]; simp
@[simp] theorem oc_Eq : Oc a (Eq' A B) ↔ Oc a A ∨ Oc a B := by rw [oc_iff]; simp
@[simp] theorem oc_Ne : Oc a (Ne' A B) ↔ Oc a A ∨ Oc a B := by rw [oc_iff]; simp
@[simp] theorem oc_An : Oc a (An A B) ↔ Oc a A ∨ Oc a B := by rw [oc_iff]; simp
@[simp] theorem oc_Or : Oc a (Or' A B) ↔ Oc a A ∨ Oc a B := by rw [oc_iff]; simp
@[simp] theorem oc_Al : Oc a (Al F) ↔ Oc a F := by rw [oc_iff]; simp
@[simp] theorem oc_Ex : Oc a (Ex' F) ↔ Oc a F := by rw [oc_iff]; simp
end
/-- A variable that occurs in x is a smaller number. -/
theorem oc_lt {a x : 𝔐.N} : Oc a x → a < x := by
  refine strong1 (R := fun x => Oc a x → a < x) (by gdd [sig_oc.ap2]) (fun x ih h => ?_) x
  obtain ⟨x0, ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, h⟩⟩ := oc_iff.mp h
  · exact h ▸ p1_lt x0
  · exact (ih _ (p1_lt x0) h).trans (p1_lt x0)
  · exact (ih _ (p2_lt x0) h).trans (p2_lt x0)
  · exact (ih _ (p1_lt x0) h).trans (p1_lt x0)

/-! ### The translation -/

/-- The code of a function sign with its arguments. -/
def fnc : ∀ {n : ℕ}, UsualPa.Fn n → (Fin n → 𝔐.N) → 𝔐.N
  | _, .zero, _ => cst 0
  | _, .succ, v => Sc (v 0)
  | _, .add, v => Ad (v 0) (v 1)
  | _, .mul, v => Mu (v 0) (v 1)
/-- **The code of a term**, with the code e a for the variable a. -/
def tT (e : α → 𝔐.N) : LA.Term α → 𝔐.N
  | .var a => e a
  | .func f ts => fnc f fun i => tT e (ts i)
/-- The variable bound by the quantifier number l, seen below k quantifiers. -/
def lv (l k : ℕ) : 𝔐.N := bv (L (k - 1 - l))
/-- **The code of a formula** below k quantifiers. Free variables have the codes e a k, the bound variable i the code b i k. -/
noncomputable def tF (e : α → ℕ → 𝔐.N) : ∀ {n : ℕ}, (Fin n → ℕ → 𝔐.N) → ℕ → LA.BoundedFormula α n → 𝔐.N
  | _, _, _, .falsum => Ne' (cst 0) (cst 0)
  | _, b, k, .equal s t => Eq' (tT (Sum.elim (fun a => e a k) fun i => b i k) s) (tT (Sum.elim (fun a => e a k) fun i => b i k) t)
  | _, _, _, .rel R _ => Empty.elim R
  | _, b, k, .imp f g => Or' (ng (tF e b k f)) (tF e b k g)
  | _, b, k, .all f => Al (tF e (Fin.snoc b (lv k)) (k + 1) f)

theorem tT_subst (e : β → 𝔐.N) (g : α → LA.Term β) (t : LA.Term α) : tT e (t.subst g) = tT (fun a => tT e (g a)) t := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg (fnc f) (funext ih)
theorem tT_relabel (e : β → 𝔐.N) (g : α → β) (t : LA.Term α) : tT e (t.relabel g) = tT (fun a => e (g a)) t := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg (fnc f) (funext ih)
theorem ins_tT {s k : 𝔐.N} {e e' : α → 𝔐.N} (h : ∀ a, ins s k (e a) = e' a) (t : LA.Term α) : ins s k (tT e t) = tT e' t := by
  induction t with
  | var a => exact h a
  | func f ts ih => cases f <;> simp [tT, fnc, ih]
theorem tm_tT {k : 𝔐.N} {e : α → 𝔐.N} (h : ∀ a, Tm k (e a)) (t : LA.Term α) : Tm k (tT e t) := by
  induction t with
  | var a => exact h a
  | func f ts ih => cases f <;> simp [tT, fnc, ih]
theorem oc_tT {c : 𝔐.N} {n : ℕ} {e : ℕ → 𝔐.N} {b : Fin n → 𝔐.N} {S : Finset ℕ} (h : ∀ a ∈ S, ¬ Oc c (e a)) (hb : ∀ i, ¬ Oc c (b i)) (t : LA.Term (ℕ ⊕ Fin n)) (ht : t.varFinsetLeft ⊆ S) :
    ¬ Oc c (tT (Sum.elim e b) t) := by
  induction t with
  | var i => cases i with
    | inl a => exact h a (ht (by simp))
    | inr i => exact hb i
  | func f ts ih =>
    have ih := fun i => ih i ((Finset.subset_biUnion_of_mem (fun i => (ts i).varFinsetLeft) (Finset.mem_univ i)).trans ht)
    cases f <;> simp [tT, fnc, ih]

theorem snoc_forall {n : ℕ} {γ : Type*} {b : Fin n → γ} {c : γ} {P : γ → Prop} (h : ∀ i, P (b i)) (hc : P c) (i : Fin (n+1)) : P ((Fin.snoc b c : Fin (n+1) → γ) i) := by
  induction i using Fin.lastCases with
  | last => simpa using hc
  | cast i => simpa using h i
theorem L_lt' {i j : ℕ} : (L i : 𝔐.N) < L j ↔ i < j := by
  have k : ∀ {i j : ℕ}, i < j → (L i : 𝔐.N) < L j := fun {i j} h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h; exact L_lt i d
  exact ⟨fun h => by_contra fun n => (Nat.lt_or_eq_of_le (Nat.le_of_not_lt n)).elim (fun g => (k g).asymm h) fun g => (g ▸ h).ne rfl, k⟩
theorem L_succ (d : ℕ) : (L (d+1) : 𝔐.N) = L d + 1 := by simp [L]

/-- ¬¬A = A for the code of a formula. -/
theorem ng_ng_tF {e : α → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b : Fin n → ℕ → 𝔐.N} {d : ℕ}, ng (ng (tF e b d φ)) = tF e b d φ := by
  induction φ with
  | falsum => intro b d; simp [tF]
  | equal t t' => intro b d; simp [tF]
  | rel R => exact R.elim
  | imp f g hf hg => intro b d; simp [tF, hf, hg]
  | all f hf => intro b d; simp [tF, hf]

/-- **A term in place of the outermost open variable**, also in the negation. e, b are the environments before, e', b' after. -/
theorem ins_tF {s : 𝔐.N} {e e' : α → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b b' : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ a j, d ≤ j → ins s (L j) (e a (j+1)) = e' a j) →
    (∀ i j, d ≤ j → ins s (L j) (b i (j+1)) = b' i j) → ins s (L d) (tF e b (d+1) φ) = tF e' b' d φ ∧ ins s (L d) (ng (tF e b (d+1) φ)) = ng (tF e' b' d φ) := by
  induction φ with
  | falsum => intro b b' d h k; simp [tF]
  | equal t t' =>
    intro b b' d h k
    have q : ∀ x : α ⊕ Fin _, ins s (L d) (Sum.elim (fun a => e a (d+1)) (fun i => b i (d+1)) x) = Sum.elim (fun a => e' a d) (fun i => b' i d) x := by
      rintro (a | i); exacts [h a d le_rfl, k i d le_rfl]
    simp [tF, ins_tT q]
  | rel R => exact R.elim
  | imp f g hf hg =>
    intro b b' d h k
    simp [tF, ng_ng_tF, hf h k, hg h k]
  | all f hf =>
    intro b b' d h k
    have q := hf (b := Fin.snoc b (lv (d+1))) (b' := Fin.snoc b' (lv d)) (d := d+1) (fun a j l => h a j (by omega)) (fun i j l => by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, lv]
        rw [ins_bv_other _ _ _ (by rw [Ne, L_inj]; omega)]
        congr 2; omega
      | cast i => simpa using k i j (by omega))
    simp only [tF, ng_Al, ins_Al, ins_Ex, ← L_succ, q, and_self]

/-- **Codes are formulas of PAT**, also the negations. -/
theorem fm_tF {e : α → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ a j, d ≤ j → Tm (L j) (e a j)) → (∀ i j, d ≤ j → Tm (L j) (b i j)) →
    Fm (L d) (tF e b d φ) ∧ Fm (L d) (ng (tF e b d φ)) := by
  induction φ with
  | falsum => intro b d h k; simp [tF]
  | equal t t' =>
    intro b d h k
    have q : ∀ x : α ⊕ Fin _, Tm (L d) (Sum.elim (fun a => e a d) (fun i => b i d) x) := by rintro (a | i); exacts [h a d le_rfl, k i d le_rfl]
    simp [tF, tm_tT q]
  | rel R => exact R.elim
  | imp f g hf hg => intro b d h k; simp [tF, ng_ng_tF, hf h k, hg h k]
  | all f hf =>
    intro b d h k
    have q := hf (b := Fin.snoc b (lv d)) (d := d+1) (fun a j l => h a j (by omega)) (fun i => snoc_forall (P := fun c : ℕ → 𝔐.N => ∀ j, d+1 ≤ j → Tm (L j) (c j)) (fun i j l => k i j (by omega))
      (fun j l => by
        rw [lv, tm_bv]
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
        have := L_lt (𝔐 := 𝔐) (d + 1 + c - 1 - d) d
        rwa [show d + 1 + c - 1 - d + d + 1 = d + 1 + c by omega] at this) i)
    simpa only [tF, ng_Al, fm_Al, fm_Ex, ← L_succ] using q

/-- **Only free variables of the formula occur in its code**, also in the negation. -/
theorem oc_tF {c : 𝔐.N} {e : ℕ → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula ℕ n) : ∀ {b : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ a ∈ φ.freeVarFinset, ∀ j, ¬ Oc c (e a j)) → (∀ i j, ¬ Oc c (b i j)) →
    ¬ Oc c (tF e b d φ) ∧ ¬ Oc c (ng (tF e b d φ)) := by
  induction φ with
  | falsum => intro b d h k; simp [tF]
  | equal t t' =>
    intro b d h k
    have q := fun t => oc_tT (c := c) (e := fun a => e a d) (b := fun i => b i d) (fun a m => h a m d) (fun i => k i d) t
    simp [tF, q t (by simp), q t' (by simp)]
  | rel R => exact R.elim
  | imp f g hf hg =>
    intro b d h k
    simp [tF, ng_ng_tF, hf (d := d) (fun a m => h a (by simp [m])) k, hg (d := d) (fun a m => h a (by simp [m])) k]
  | all f hf =>
    intro b d h k
    simpa only [tF, ng_Al, oc_Al, oc_Ex] using hf (d := d+1) h fun i => snoc_forall (P := fun x : ℕ → 𝔐.N => ∀ j, ¬ Oc c (x j)) k (fun j => by simp [lv]) i

/-! ### mathlib's operations -/

theorem tF_subst (e : β → ℕ → 𝔐.N) (g : α → LA.Term β) {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b : Fin n → ℕ → 𝔐.N} {d : ℕ}, tF e b d (φ.subst g) = tF (fun a j => tT (fun x => e x j) (g a)) b d φ := by
  induction φ with
  | falsum => intro b d; rfl
  | equal t t' =>
    intro b d
    have q : (fun x : α ⊕ Fin _ => tT (Sum.elim (fun a => e a d) fun i => b i d) ((Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr)) x)) =
        Sum.elim (fun a => tT (fun x => e x d) (g a)) fun i => b i d := by
      funext x; rcases x with a | i
      · exact tT_relabel _ _ _
      · rfl
    change Eq' (tT _ (Term.subst _ _)) (tT _ (Term.subst _ _)) = _
    rw [tT_subst, tT_subst, q]; rfl
  | rel R => exact R.elim
  | imp f g hf hg => intro b d; exact congrArg₂ (fun x y => Or' (ng x) y) hf hg
  | all f hf => intro b d; exact congrArg (fun x => Al x) hf

theorem tF_relabel (e : β → ℕ → 𝔐.N) {n : ℕ} (g : α → β ⊕ Fin n) {k : ℕ} (φ : LA.BoundedFormula α k) : ∀ {b : Fin (n+k) → ℕ → 𝔐.N} {d : ℕ},
    tF e b d (φ.relabel g) = tF (fun a => Sum.elim e (fun i => b (Fin.castAdd k i)) (g a)) (fun i => b (Fin.natAdd n i)) d φ := by
  induction φ with
  | falsum => intro b d; rfl
  | @equal k t t' =>
    intro b d
    have q : (fun x => Sum.elim (fun a => e a d) (fun i => b i d) (BoundedFormula.relabelAux g k x)) =
        Sum.elim (fun a => (Sum.elim e (fun i => b (Fin.castAdd k i)) (g a) : ℕ → 𝔐.N) d) fun i => b (Fin.natAdd n i) d := by
      funext x; rcases x with a | i
      · simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl, Sum.elim_inl]
        rcases g a with c | c <;> simp
      · simp [BoundedFormula.relabelAux]
    change Eq' (tT _ (Term.relabel _ _)) (tT _ (Term.relabel _ _)) = _
    rw [tT_relabel, tT_relabel, q]; rfl
  | rel R => exact R.elim
  | imp f g hf hg => intro b d; rw [BoundedFormula.relabel_imp]; exact congrArg₂ (fun x y => Or' (ng x) y) hf hg
  | @all k f hf =>
    intro b d
    rw [BoundedFormula.relabel_all]
    refine congrArg (fun x => Al x) ((hf (b := Fin.snoc b (lv d)) (d := d+1)).trans ?_)
    have a1 : (fun i => (Fin.snoc b (lv d) : Fin (n+k+1) → ℕ → 𝔐.N) (Fin.castAdd (k+1) i)) = fun i => b (Fin.castAdd k i) := by
      funext i; exact Fin.snoc_castSucc (α := fun _ => ℕ → 𝔐.N) (lv d) b (Fin.castAdd k i)
    have a2 : (fun i => (Fin.snoc b (lv d) : Fin (n+k+1) → ℕ → 𝔐.N) (Fin.natAdd n i)) = Fin.snoc (fun i => b (Fin.natAdd n i)) (lv d) := by
      funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact Fin.snoc_last (α := fun _ => ℕ → 𝔐.N) (lv d) b
      | cast i => rw [Fin.snoc_castSucc]; exact Fin.snoc_castSucc (α := fun _ => ℕ → 𝔐.N) (lv d) b (Fin.natAdd n i)
    exact congrArg₂ (fun x y => tF (fun a => Sum.elim e x (g a)) y (d+1) f) a1 a2

theorem tF_toFormula (e : α → ℕ → 𝔐.N) {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b : Fin n → ℕ → 𝔐.N} {b₀ : Fin 0 → ℕ → 𝔐.N} {d : ℕ}, tF (Sum.elim e b) b₀ d φ.toFormula = tF e b d φ := by
  induction φ with
  | falsum => intro b b₀ d; rfl
  | equal t t' =>
    intro b b₀ d
    have q : (fun x => (Sum.elim (fun a => (Sum.elim e b a : ℕ → 𝔐.N) d) (fun i => b₀ i d) (Sum.inl x) : 𝔐.N)) = Sum.elim (fun a => e a d) fun i => b i d := by
      funext x; rcases x with a | i <;> rfl
    change Eq' (tT _ (Term.relabel _ _)) (tT _ (Term.relabel _ _)) = _
    rw [tT_relabel, tT_relabel, q]; rfl
  | rel R => exact R.elim
  | imp f g hf hg => intro b b₀ d; exact congrArg₂ (fun x y => Or' (ng x) y) hf hg
  | @all n f hf =>
    intro b b₀ d
    refine congrArg (fun x => Al x) ((tF_relabel (n := 1) (k := 0) _ _ _).trans ?_)
    rw [← hf (b := Fin.snoc b (lv d)) (b₀ := fun i => i.elim0)]
    refine congrArg₂ (fun x y => tF x y (d+1) f.toFormula) (funext fun a => ?_) (funext fun i => i.elim0)
    rcases a with a | i
    · rfl
    · induction i using Fin.lastCases with
      | last => simp [Fin.snoc]
      | cast i => simp [Fin.snoc]

/-! ### Formulas, formulas with a place, instances -/

/-- The free variable a. -/
def e0 (a : ℕ) (_ : ℕ) : 𝔐.N := fv (L a)
/-- The code of a term without bound variables. -/
def ct (t : LA.Term ℕ) : 𝔐.N := tT (fun a => fv (L a)) t
/-- **The code of a formula.** -/
noncomputable def co (φ : Form) : 𝔐.N := tF e0 (fun i => i.elim0) 0 φ
/-- **The code of A(x)**, x open. -/
noncomputable def op (φ : Form1) : 𝔐.N := tF e0 (fun _ => lv 0) 1 φ
/-- **The code of A(c)**, for a code c of a term without bound variables. -/
noncomputable def cl (φ : Form1) (c : 𝔐.N) : 𝔐.N := tF e0 (fun _ _ => c) 0 φ

section
variable (φ : Form1) (ψ χ : Form) (t : LA.Term ℕ) (c : 𝔐.N)
theorem L_zero : (L 0 : 𝔐.N) = 0 := by simp [L]
theorem ins_op : ins c 0 (op φ) = cl φ c ∧ ins c 0 (ng (op φ)) = ng (cl φ c) := by
  rw [← L_zero]
  exact ins_tF φ (fun a j _ => ins_fv _ _ _) (fun i j _ => ins_bv_same _ _)
theorem co_all : (co (φ.all : Form) : 𝔐.N) = Al (op φ) := by
  refine congrArg (fun x => Al (tF e0 x 1 φ)) (funext fun i => ?_)
  rw [Fin.fin_one_eq_zero i]; rfl
theorem co_imp : (co (ψ.imp χ) : 𝔐.N) = Or' (ng (co ψ)) (co χ) := rfl
theorem op_imp (φ' : Form1) : (op (φ.imp φ') : 𝔐.N) = Or' (ng (op φ)) (op φ') := rfl
theorem co_bot : (co (⊥ : Form) : 𝔐.N) = Ne' (cst 0) (cst 0) := rfl
theorem co_equal (s t : LA.Term ℕ) : (co (s.equal t) : 𝔐.N) = Eq' (ct s) (ct t) := by
  change Eq' (tT _ (Term.relabel _ _)) (tT _ (Term.relabel _ _)) = _
  rw [tT_relabel, tT_relabel]; rfl
/-- **A(t)**: the code of `inst`. -/
theorem co_inst : (co (UsualPa.inst φ t) : 𝔐.N) = cl φ (ct t) := by
  refine (tF_subst _ _ _).trans ?_
  rw [cl, ← tF_toFormula e0 φ (b₀ := fun i => i.elim0)]
  refine congrArg (fun x => tF x _ 0 φ.toFormula) (funext fun a => ?_)
  rcases a with a | i <;> rfl
/-- **A(Sx)**: the code of `next`, with c in place of x. -/
theorem cl_next : cl (UsualPa.next φ) c = cl φ (Sc c) := by
  refine (tF_relabel (n := 1) (k := 0) _ _ _).trans ((tF_subst _ _ _).trans ?_)
  rw [cl, ← tF_toFormula e0 φ (b₀ := fun i => i.elim0)]
  refine congrArg₂ (fun x y => tF x y 0 φ.toFormula) (funext fun a => ?_) (funext fun i => i.elim0)
  rcases a with a | i <;> rfl
theorem fm_co : Fm 0 (co ψ : 𝔐.N) ∧ Fm 0 (ng (co ψ : 𝔐.N)) := by
  rw [← L_zero]; exact fm_tF ψ (fun a j _ => tm_fv) fun i => i.elim0
theorem fm_op : Fm 1 (op φ : 𝔐.N) ∧ Fm 1 (ng (op φ : 𝔐.N)) := by
  have := fm_tF (𝔐 := 𝔐) (e := e0) φ (b := fun _ => lv 0) (d := 1) (fun a j _ => tm_fv) (fun _ j l => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [lv, tm_bv, show 1 + c - 1 - 0 = c by omega, add_comm]; exact L_lt c 0)
  rwa [show (L 1 : 𝔐.N) = 1 by simp [L] ] at this
variable {c}
theorem fm_cl (h : ∀ j : ℕ, Tm (L j) c) : Fm 0 (cl φ c) ∧ Fm 0 (ng (cl φ c)) := by
  rw [← L_zero]; exact fm_tF φ (fun a j _ => tm_fv) fun _ j _ => h j
theorem tm_ct (k : 𝔐.N) : Tm k (ct t) := tm_tT (fun _ => tm_fv) t
theorem oc_co {a : ℕ} (h : a ∉ ψ.freeVarFinset) : ¬ Oc (L a : 𝔐.N) (co ψ) ∧ ¬ Oc (L a : 𝔐.N) (ng (co ψ)) :=
  oc_tF ψ (fun b m j => by rw [e0, oc_fv, L_inj]; rintro rfl; exact h m) fun i => i.elim0
theorem oc_op {a : ℕ} (h : a ∉ φ.freeVarFinset) : ¬ Oc (L a : 𝔐.N) (op φ) ∧ ¬ Oc (L a : 𝔐.N) (ng (op φ)) :=
  oc_tF φ (fun b m j => by rw [e0, oc_fv, L_inj]; rintro rfl; exact h m) fun i j => oc_bv _ _
end
end LogicUnity.CrossRepo.WeakBase.Gtz.Std
