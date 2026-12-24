import LogicUnity.CrossRepo.RoadWeakBaseGtzStdPa

/-!
# WEAK BASE, PAT on ℕ: what is derived is true

The model is `standard`, that is ℕ with all sets.

* `vl v β t`: the value of a term, v for the free and β for the bound variables. `Tr v β A`: A is true.
* `tr_ins`: a term in place of a variable. `tr_oc`: variables that do not occur do not matter.
* **`der_true`: if `Der d`, then for every v some formula of the end sequent is true.**
* **`tr_co`: the code of φ is true if and only if φ is true in ℕ**, `Formula.Realize`.
* **`co_true`: if a derivation of PAT has at most the code of φ in its end sequent, φ is true in ℕ.**
-/

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open FirstOrder FirstOrder.Language
open LogicUnity.CrossRepo.UsualPa (LA Form Form1)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The numbers of the model `standard`. -/
abbrev Q : Type := standard.N
theorem q_ind {R : Q → Prop} (h : ∀ x : Q, (∀ y : Q, y < x → R y) → R x) (x : Q) : R x := by
  have k : ∀ n : ℕ, ∀ x : Q, @LE.le ℕ _ x n → R x := by
    intro n
    induction n with
    | zero =>
      refine fun x l => h x fun y g => ?_
      obtain ⟨d, e⟩ := (lt_iff _ _).mp g
      have e : @Eq ℕ x (Nat.succ (Nat.add y d)) := e
      rw [e] at l
      exact absurd l (Nat.not_succ_le_zero _)
    | succ n ih =>
      refine fun x l => h x fun y g => ih y ?_
      obtain ⟨d, e⟩ := (lt_iff _ _).mp g
      have e : @Eq ℕ x (Nat.succ (Nat.add y d)) := e
      rw [e] at l
      exact (Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ l)
  exact k x x (Nat.le_refl _)
theorem L_std (a : ℕ) : (L a : Q) = a := by
  induction a with
  | zero => exact L_zero
  | succ a ih => rw [L_succ, ih]; rfl

/-! ### Values and truth -/

/-- m for the variable 0, the others one further. -/
def cn (m : ℕ) (β : Q → ℕ) : Q → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i m β
@[simp] theorem cn_zero (m : ℕ) (β : Q → ℕ) : cn m β 0 = m := rfl
@[simp] theorem cn_succ (m : ℕ) (β : Q → ℕ) (i : Q) : cn m β (i + 1) = β i := rfl

theorem fix_ex {γ : Type} (G : ∀ t : Q, (∀ y : Q, y < t → γ) → γ) : ∃ F : Q → γ, ∀ t, F t = G t fun y _ => F y :=
  have wf : WellFounded fun x y : Q => x < y := ⟨q_ind fun x h => .intro x h⟩
  ⟨wf.fix G, fun t => wf.fix_eq G t⟩
open Classical in
theorem vl_ex : ∃ F : (Q → ℕ) → (Q → ℕ) → Q → ℕ, ∀ v β t, F v β t = if t = 0 then 0 else if hd t = L 1 then v (p1 t) else if hd t = L 2 then β (p1 t) else
    if hd t = L 3 then F v β (p1 t) + 1 else if hd t = L 4 then F v β (p1 t) + F v β (p2 t) else if hd t = L 5 then F v β (p1 t) * F v β (p2 t) else 0 := by
  obtain ⟨F, e⟩ := fix_ex (γ := (Q → ℕ) → (Q → ℕ) → ℕ) fun t f v β => if h : t = 0 then 0 else if hd t = L 1 then v (p1 t) else if hd t = L 2 then β (p1 t) else
    if hd t = L 3 then f (p1 t) (p1_lt h) v β + 1 else if hd t = L 4 then f (p1 t) (p1_lt h) v β + f (p2 t) (p2_lt h) v β else if hd t = L 5 then f (p1 t) (p1_lt h) v β * f (p2 t) (p2_lt h) v β else 0
  refine ⟨fun v β t => F t v β, fun v β t => ?_⟩
  beta_reduce
  rw [e]; split_ifs <;> rfl
/-- **The value of a term.** -/
noncomputable def vl (v β : Q → ℕ) (t : Q) : ℕ := vl_ex.choose v β t
open Classical in
theorem vl_def (v β : Q → ℕ) (t : Q) : vl v β t = if t = 0 then 0 else if hd t = L 1 then v (p1 t) else if hd t = L 2 then β (p1 t) else
    if hd t = L 3 then vl v β (p1 t) + 1 else if hd t = L 4 then vl v β (p1 t) + vl v β (p2 t) else if hd t = L 5 then vl v β (p1 t) * vl v β (p2 t) else 0 := vl_ex.choose_spec v β t

open Classical in
theorem tr_ex : ∃ F : (Q → ℕ) → Q → (Q → ℕ) → Prop, ∀ v A β, F v A β = if A = 0 then False else if hd A = L 6 then vl v β (p1 A) = vl v β (p2 A) else if hd A = L 7 then vl v β (p1 A) ≠ vl v β (p2 A) else
    if hd A = L 8 then F v (p1 A) β ∧ F v (p2 A) β else if hd A = L 9 then F v (p1 A) β ∨ F v (p2 A) β else if hd A = L 10 then ∀ m, F v (p1 A) (cn m β) else if hd A = L 11 then ∃ m, F v (p1 A) (cn m β) else False := by
  obtain ⟨F, e⟩ := fix_ex (γ := (Q → ℕ) → (Q → ℕ) → Prop) fun A f v β => if h : A = 0 then False else if hd A = L 6 then vl v β (p1 A) = vl v β (p2 A) else if hd A = L 7 then vl v β (p1 A) ≠ vl v β (p2 A) else
    if hd A = L 8 then f (p1 A) (p1_lt h) v β ∧ f (p2 A) (p2_lt h) v β else if hd A = L 9 then f (p1 A) (p1_lt h) v β ∨ f (p2 A) (p2_lt h) v β else
    if hd A = L 10 then ∀ m, f (p1 A) (p1_lt h) v (cn m β) else if hd A = L 11 then ∃ m, f (p1 A) (p1_lt h) v (cn m β) else False
  refine ⟨fun v A β => F A v β, fun v A β => ?_⟩
  beta_reduce
  rw [e]; split_ifs <;> rfl
/-- **A is true.** -/
def Tr (v β : Q → ℕ) (A : Q) : Prop := tr_ex.choose v A β
open Classical in
theorem tr_def (v β : Q → ℕ) (A : Q) : Tr v β A = if A = 0 then False else if hd A = L 6 then vl v β (p1 A) = vl v β (p2 A) else if hd A = L 7 then vl v β (p1 A) ≠ vl v β (p2 A) else
    if hd A = L 8 then Tr v β (p1 A) ∧ Tr v β (p2 A) else if hd A = L 9 then Tr v β (p1 A) ∨ Tr v β (p2 A) else if hd A = L 10 then ∀ m, Tr v (cn m β) (p1 A) else if hd A = L 11 then ∃ m, Tr v (cn m β) (p1 A) else False :=
  tr_ex.choose_spec v A β

section
variable (v β : Q → ℕ) (n s t A B F : Q)
@[simp] theorem vl_cst : vl v β (cst n) = 0 := by rw [vl_def]; simp
@[simp] theorem vl_fv : vl v β (fv n) = v n := by rw [vl_def]; simp
@[simp] theorem vl_bv : vl v β (bv n) = β n := by rw [vl_def]; simp
@[simp] theorem vl_Sc : vl v β (Sc t) = vl v β t + 1 := by rw [vl_def]; simp
@[simp] theorem vl_Ad : vl v β (Ad s t) = vl v β s + vl v β t := by rw [vl_def]; simp
@[simp] theorem vl_Mu : vl v β (Mu s t) = vl v β s * vl v β t := by rw [vl_def]; simp
@[simp] theorem tr_Eq : Tr v β (Eq' s t) ↔ vl v β s = vl v β t := by rw [tr_def]; simp
@[simp] theorem tr_Ne : Tr v β (Ne' s t) ↔ vl v β s ≠ vl v β t := by rw [tr_def]; simp
@[simp] theorem tr_An : Tr v β (An A B) ↔ Tr v β A ∧ Tr v β B := by rw [tr_def]; simp
@[simp] theorem tr_Or : Tr v β (Or' A B) ↔ Tr v β A ∨ Tr v β B := by rw [tr_def]; simp
@[simp] theorem tr_Al : Tr v β (Al F) ↔ ∀ m, Tr v (cn m β) F := by rw [tr_def]; simp
@[simp] theorem tr_Ex : Tr v β (Ex' F) ↔ ∃ m, Tr v (cn m β) F := by rw [tr_def]; simp
end

/-- Induction on terms. -/
theorem tm_rec {k : Q} {R : Q → Prop} (c : R (cst 0)) (f : ∀ a, R (fv a)) (b : ∀ i, i < k → R (bv i)) (S : ∀ t, R t → R (Sc t)) (A : ∀ s t, R s → R t → R (Ad s t)) (M : ∀ s t, R s → R t → R (Mu s t))
    {t : Q} : Tm k t → R t := by
  refine q_ind (R := fun t => Tm k t → R t) (fun t ih h => ?_) t
  have l1 : t ≠ 0 → p1 t < t := p1_lt
  have l2 : t ≠ 0 → p2 t < t := p2_lt
  rcases tm_iff.mp h with e | e | ⟨e, l⟩ | ⟨e, h⟩ | ⟨e | e, h, k⟩
  · exact e ▸ c
  · rw [e]; exact f _
  · rw [e]; exact b _ l
  · have t0 : t ≠ 0 := by rw [e]; exact nd_ne _ _ _
    rw [e]; exact S _ (ih _ (l1 t0) h)
  · have t0 : t ≠ 0 := by rw [e]; exact nd_ne _ _ _
    rw [e]; exact A _ _ (ih _ (l1 t0) h) (ih _ (l2 t0) k)
  · have t0 : t ≠ 0 := by rw [e]; exact nd_ne _ _ _
    rw [e]; exact M _ _ (ih _ (l1 t0) h) (ih _ (l2 t0) k)
/-- Induction on formulas. -/
theorem fm_rec {R : Q → Q → Prop} (E : ∀ k s t, Tm k s → Tm k t → R k (Eq' s t)) (N : ∀ k s t, Tm k s → Tm k t → R k (Ne' s t)) (A : ∀ k A B, R k A → R k B → R k (An A B)) (O : ∀ k A B, R k A → R k B → R k (Or' A B))
    (U : ∀ k F, R (k+1) F → R k (Al F)) (X : ∀ k F, R (k+1) F → R k (Ex' F)) {k x : Q} : Fm k x → R k x := by
  refine q_ind (R := fun x => ∀ k, Fm k x → R k x) (fun x ih k h => ?_) x k
  have l1 : x ≠ 0 → p1 x < x := p1_lt
  have l2 : x ≠ 0 → p2 x < x := p2_lt
  rcases fm_iff.mp h with ⟨e | e, h, k⟩ | ⟨e | e, h, k⟩ | ⟨e | e, h⟩ <;> have t0 : x ≠ 0 := (by rw [e]; exact nd_ne _ _ _)
  · rw [e]; exact E _ _ _ h k
  · rw [e]; exact N _ _ _ h k
  · rw [e]; exact A _ _ _ (ih _ (l1 t0) _ h) (ih _ (l2 t0) _ k)
  · rw [e]; exact O _ _ _ (ih _ (l1 t0) _ h) (ih _ (l2 t0) _ k)
  · rw [e]; exact U _ _ (ih _ (l1 t0) _ h)
  · rw [e]; exact X _ _ (ih _ (l1 t0) _ h)

/-- The value of a term without bound variables does not depend on them. -/
theorem vl_closed {v β γ : Q → ℕ} {t : Q} (h : Tm 0 t) : vl v β t = vl v γ t := by
  refine tm_rec (R := fun t => vl v β t = vl v γ t) (by simp) (by simp) (fun i l => absurd l (RCA0.not_lt_zero i)) ?_ ?_ ?_ h
  · intro t h; simp [h]
  · intro s t h k; simp [h, k]
  · intro s t h k; simp [h, k]

open Classical in
theorem vl_ins {v β : Q → ℕ} {s k K t : Q} (h : Tm K t) : vl v β (ins s k t) = vl v (Function.update β k (vl v β s)) t := by
  refine tm_rec (R := fun t => vl v β (ins s k t) = vl v (Function.update β k (vl v β s)) t) (by simp) (by simp) (fun i _ => ?_) ?_ ?_ ?_ h
  · by_cases e : i = k
    · rw [e, ins_bv_same, vl_bv, Function.update_self]
    · rw [ins_bv_other _ _ _ e, vl_bv, vl_bv, Function.update_of_ne e]
  · intro t h; simp [h]
  · intro s t h k; simp [h, k]
  · intro s t h k; simp [h, k]

open Classical in
theorem cn_update (m c : ℕ) (β : Q → ℕ) (k : Q) : Function.update (cn m β) (k+1) c = cn m (Function.update β k c) := by
  funext i
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [Function.update_of_ne (RCA0.succ_ne_zero k).symm]; rfl
  · by_cases e : i = k
    · rw [e, Function.update_self, cn_succ, Function.update_self]
    · rw [Function.update_of_ne fun q => e (RCA0.succ_inj _ _ q), cn_succ, cn_succ, Function.update_of_ne e]
open Classical in
theorem cn_eq (m : ℕ) (β : Q → ℕ) : cn m β = Function.update (cn 0 β) 0 m := by
  funext i
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (RCA0.succ_ne_zero i)]; rfl

open Classical in
/-- **A term in place of a variable**, also in the negation. -/
theorem tr_ins {v : Q → ℕ} {s K A : Q} (hs : Tm 0 s) (h : Fm K A) : ∀ (β : Q → ℕ) (k : Q), (Tr v β (ins s k A) ↔ Tr v (Function.update β k (vl v β s)) A) ∧ (Tr v β (ng (ins s k A)) ↔ ¬ Tr v (Function.update β k (vl v β s)) A) := by
  have q : ∀ (β : Q → ℕ) (k : Q) (m : ℕ), Function.update (cn m β) (k+1) (vl v (cn m β) s) = cn m (Function.update β k (vl v β s)) := fun β k m => by rw [cn_update, vl_closed hs]
  refine fm_rec (R := fun _ A => ∀ (β : Q → ℕ) (k : Q), (Tr v β (ins s k A) ↔ Tr v (Function.update β k (vl v β s)) A) ∧ (Tr v β (ng (ins s k A)) ↔ ¬ Tr v (Function.update β k (vl v β s)) A)) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro K s' t h k β i; simp [vl_ins h, vl_ins k]
  · intro K s' t h k β i; simp [vl_ins h, vl_ins k]
  · intro K A B h k β i; simp only [ins_An, ng_An, tr_An, tr_Or, h β i, k β i]; tauto
  · intro K A B h k β i; simp only [ins_Or, ng_Or, tr_An, tr_Or, h β i, k β i]; tauto
  · intro K F h β i; simp only [ins_Al, ng_Al, tr_Al, tr_Ex, (h _ _).1, (h _ _).2, q, not_forall, and_self]
  · intro K F h β i; simp only [ins_Ex, ng_Ex, tr_Al, tr_Ex, (h _ _).1, (h _ _).2, q, not_exists, and_self]
theorem tr_ng {v : Q → ℕ} {K A : Q} (h : Fm K A) : ∀ β : Q → ℕ, Tr v β (ng A) ↔ ¬ Tr v β A := by
  refine fm_rec (R := fun _ A => ∀ β : Q → ℕ, Tr v β (ng A) ↔ ¬ Tr v β A) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro K s t _ _ β; simp
  · intro K s t _ _ β; simp
  · intro K A B h k β; simp only [ng_An, tr_An, tr_Or, h, k]; tauto
  · intro K A B h k β; simp only [ng_Or, tr_An, tr_Or, h, k]; tauto
  · intro K F h β; simp only [ng_Al, tr_Al, tr_Ex, h, not_forall]
  · intro K F h β; simp only [ng_Ex, tr_Al, tr_Ex, h, not_exists]

section
variable {a x : Q}
theorem oc_p1 (x0 : x ≠ 0) (h : ¬ Oc a x) (k : Bin (hd x) ∨ Qu (hd x)) : ¬ Oc a (p1 x) := fun o => h (oc_iff.mpr ⟨x0, .inr (k.elim (fun b => .inl ⟨b, .inl o⟩) fun q => .inr ⟨q, o⟩)⟩)
theorem oc_p2 (x0 : x ≠ 0) (h : ¬ Oc a x) (k : Bin (hd x)) : ¬ Oc a (p2 x) := fun o => h (oc_iff.mpr ⟨x0, .inr (.inl ⟨k, .inr o⟩)⟩)
open Classical in
theorem vl_oc {v β : Q → ℕ} {m : ℕ} (x : Q) : ¬ Oc a x → vl (Function.update v a m) β x = vl v β x := by
  refine q_ind (R := fun x => ¬ Oc a x → vl (Function.update v a m) β x = vl v β x) (fun x ih h => ?_) x
  rw [vl_def, vl_def v β x]
  by_cases x0 : x = 0
  · rw [if_pos x0, if_pos x0]
  rw [if_neg x0, if_neg x0]
  have i1 := fun k => ih _ (p1_lt x0) (oc_p1 x0 h k)
  have i2 := fun k => ih _ (p2_lt x0) (oc_p2 x0 h k)
  by_cases h1 : hd x = L 1
  · rw [if_pos h1, if_pos h1, Function.update_of_ne fun e => h (oc_iff.mpr ⟨x0, .inl ⟨h1, e⟩⟩)]
  rw [if_neg h1, if_neg h1]
  by_cases h3 : hd x = L 3
  · simp [h3, i1 (.inl (by simp [Bin, h3]))]
  by_cases h4 : hd x = L 4
  · simp [h4, i1 (.inl (by simp [Bin, h4])), i2 (by simp [Bin, h4])]
  by_cases h5 : hd x = L 5
  · simp [h5, i1 (.inl (by simp [Bin, h5])), i2 (by simp [Bin, h5])]
  simp only [if_neg h3, if_neg h4, if_neg h5]
open Classical in
/-- **Variables that do not occur do not matter.** -/
theorem tr_oc {v : Q → ℕ} {m : ℕ} (x : Q) : ¬ Oc a x → ∀ β : Q → ℕ, Tr (Function.update v a m) β x ↔ Tr v β x := by
  refine q_ind (R := fun x => ¬ Oc a x → ∀ β : Q → ℕ, Tr (Function.update v a m) β x ↔ Tr v β x) (fun x ih h β => ?_) x
  rw [tr_def, tr_def v β x]
  by_cases x0 : x = 0
  · rw [if_pos x0, if_pos x0]
  rw [if_neg x0, if_neg x0]
  have i1 := fun k => ih _ (p1_lt x0) (oc_p1 x0 h k)
  have i2 := fun k => ih _ (p2_lt x0) (oc_p2 x0 h k)
  have t1 := fun k => vl_oc (v := v) (β := β) (m := m) _ (oc_p1 x0 h k)
  have t2 := fun k => vl_oc (v := v) (β := β) (m := m) _ (oc_p2 x0 h k)
  by_cases h6 : hd x = L 6
  · simp only [if_pos h6]; rw [t1 (.inl (by simp [Bin, h6])), t2 (by simp [Bin, h6])]
  by_cases h7 : hd x = L 7
  · simp only [if_neg h6, if_pos h7]; rw [t1 (.inl (by simp [Bin, h7])), t2 (by simp [Bin, h7])]
  by_cases h8 : hd x = L 8
  · simp only [if_neg h6, if_neg h7, if_pos h8]; rw [i1 (.inl (by simp [Bin, h8])), i2 (by simp [Bin, h8])]
  by_cases h9 : hd x = L 9
  · simp only [if_neg h6, if_neg h7, if_neg h8, if_pos h9]; rw [i1 (.inl (by simp [Bin, h9])), i2 (by simp [Bin, h9])]
  by_cases h10 : hd x = L 10
  · simp only [if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]; exact forall_congr' fun _ => i1 (.inr (by simp [Qu, h10])) _
  by_cases h11 : hd x = L 11
  · simp only [if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]; exact exists_congr fun _ => i1 (.inr (by simp [Qu, h11])) _
  simp only [if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]
end

/-! ### What is derived is true -/

/-- The bound variables at the outside. -/
def β0 : Q → ℕ := fun _ => 0
open Classical in
theorem upd0 (m : ℕ) : Function.update β0 0 m = cn m β0 := by
  rw [cn_eq]; congr 1; funext i; rcases zero_or_succ i with rfl | ⟨i, rfl⟩ <;> rfl
/-- Every axiom is true. -/
theorem ax_true {j s t u w : Q} (h : Ix j) (v : Q → ℕ) : ∃ X, Mem X (axl j s t u w) ∧ Tr v β0 X := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [axl, or_and_right, exists_or]
  all_goals grind

open Classical in
/-- **What PAT derives is true**: for all values of the free variables some formula of the end sequent is true. -/
theorem der_true {d : Q} : Der d → ∀ v : Q → ℕ, ∃ X, Mem X (need d) ∧ Tr v β0 X := by
  refine q_ind (R := fun d => Der d → ∀ v : Q → ℕ, ∃ X, Mem X (need d) ∧ Tr v β0 X) (fun d ih h v => ?_) d
  have l4 : ∀ {j a b c e f}, d = dn j a b c e f → e < d := fun {j a b c e f} g => by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, d = dn j a b c e f → f < d := fun {j a b c e f} g => by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  rcases der_cases h with ⟨j, s, t, u, w, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨A, t, e, g⟩ | ⟨A, a, e, g⟩ | ⟨A, a, t, e, f, g⟩ | ⟨C, e, f, g⟩ <;> rw [g] at h ⊢
  · rw [need_ax]; exact ax_true (der_ax.mp h).1 v
  · obtain ⟨-, -, h⟩ := der_or.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v
    by_cases q : X = if i = 0 then A else B
    · refine ⟨_, need_or.mpr (.inl rfl), (tr_Or _ _ _ _).mpr ?_⟩
      split_ifs at q
      exacts [.inl (q ▸ x), .inr (q ▸ x)]
    · exact ⟨X, need_or.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨-, h, k⟩ := der_and.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v
    obtain ⟨Y, n, y⟩ := ih f (l5 g) k v
    by_cases q : X = A
    · by_cases r : Y = B
      · exact ⟨_, need_and.mpr (.inl rfl), (tr_An _ _ _ _).mpr ⟨q ▸ x, r ▸ y⟩⟩
      · exact ⟨Y, need_and.mpr (.inr (.inr ⟨n, r⟩)), y⟩
    · exact ⟨X, need_and.mpr (.inr (.inl ⟨m, q⟩)), x⟩
  · obtain ⟨F, ht, h⟩ := der_ex.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v
    by_cases q : X = ins t 0 A
    · refine ⟨_, need_exi.mpr (.inl rfl), (tr_Ex _ _ _).mpr ⟨vl v β0 t, ?_⟩⟩
      rwa [q, (tr_ins ht (fm_Ex.mp F) _ _).1, upd0] at x
    · exact ⟨X, need_exi.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨F, h, oA, o⟩ := der_all.mp h
    by_cases T : Tr v β0 (Al A)
    · exact ⟨_, need_all.mpr (.inl rfl), T⟩
    obtain ⟨c, T⟩ := not_forall.mp (mt (tr_Al _ _ _).mpr T)
    obtain ⟨X, m, x⟩ := ih e (l4 g) h (Function.update v a c)
    by_cases q : X = ins (fv a) 0 A
    · rw [q, (tr_ins tm_fv (fm_Al.mp F) _ _).1, vl_fv, Function.update_self, upd0, tr_oc _ oA] at x
      exact absurd x T
    · exact ⟨X, need_all.mpr (.inr ⟨m, q⟩), (tr_oc _ (o X m q) _).mp x⟩
  · obtain ⟨F, ht, h, k, oA, o⟩ := der_ind.mp h
    by_contra T
    have T : ∀ X, Mem X (need (dInd A a t e f)) → ¬ Tr v β0 X := fun X m x => T ⟨X, m, x⟩
    have P : ∀ c, Tr v (cn c β0) A := by
      intro c
      induction c with
      | zero =>
        obtain ⟨X, m, x⟩ := ih e (l4 g) h v
        by_cases q : X = ins (cst 0) 0 A
        · rwa [q, (tr_ins tm_zero F _ _).1, vl_cst, upd0] at x
        · exact absurd x (T X (need_ind.mpr (.inr (.inl ⟨m, q⟩))))
      | succ c ic =>
        obtain ⟨X, m, x⟩ := ih f (l5 g) k (Function.update v a c)
        by_cases q : X = ng (ins (fv a) 0 A)
        · rw [q, (tr_ins tm_fv F _ _).2, vl_fv, Function.update_self, upd0, tr_oc _ oA] at x
          exact absurd ic x
        by_cases r : X = ins (Sc (fv a)) 0 A
        · rwa [r, (tr_ins (tm_Sc.mpr tm_fv) F _ _).1, vl_Sc, vl_fv, Function.update_self, upd0, tr_oc _ oA] at x
        · exact absurd ((tr_oc _ (o X m q r) _).mp x) (T X (need_ind.mpr (.inr (.inr ⟨m, q, r⟩))))
    refine T _ (need_ind.mpr (.inl rfl)) ?_
    rw [(tr_ins ht F _ _).1, upd0]
    exact P _
  · obtain ⟨F, h, k⟩ := der_cut.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v
    obtain ⟨Y, n, y⟩ := ih f (l5 g) k v
    by_cases q : X = C
    · refine ⟨Y, need_cut.mpr (.inr ⟨n, fun r => ?_⟩), y⟩
      exact (tr_ng F _).mp (r ▸ y) (q ▸ x)
    · exact ⟨X, need_cut.mpr (.inl ⟨m, q⟩), x⟩

/-! ### The code of φ says the same as φ -/

theorem vl_tT {α : Type} {v β : Q → ℕ} {e : α → Q} (t : LA.Term α) : vl v β (tT e t) = t.realize fun a => vl v β (e a) := by
  induction t with
  | var a => rfl
  | func f ts ih => cases f <;> simp [tT, fnc, ih, Term.realize] <;> rfl
theorem tr_tF (v : Q → ℕ) {n : ℕ} (φ : LA.BoundedFormula ℕ n) : ∀ {W : Fin n → ℕ} {β : Q → ℕ}, (∀ i : Fin n, β (L (n - 1 - i)) = W i) → (Tr v β (tF e0 (fun i => lv i) n φ) ↔ φ.Realize (fun a => v (L a)) W) := by
  induction φ with
  | falsum => intro W β h; simp [tF, BoundedFormula.Realize]
  | @equal n t t' =>
    intro W β h
    have q : (fun x : ℕ ⊕ Fin n => vl v β (Sum.elim (fun a => e0 a n) (fun i : Fin n => lv i n) x)) = Sum.elim (fun a => v (L a)) W := by
      funext x; rcases x with a | i
      · exact vl_fv _ _ _
      · exact (vl_bv _ _ _).trans (h i)
    rw [tF, tr_Eq, vl_tT, vl_tT, q]; rfl
  | rel R => exact R.elim
  | @imp n f g hf hg =>
    intro W β h
    have F := (fm_tF (𝔐 := standard) (e := e0) (b := fun i : Fin n => lv i) (d := n) f (fun _ _ _ => tm_fv) fun i j l => by
      rw [lv, tm_bv, L_lt']; omega).1
    rw [tF, tr_Or, tr_ng F, hf h, hg h, ← imp_iff_not_or]; rfl
  | @all n f hf =>
    intro W β h
    have e : (Fin.snoc (fun i : Fin n => lv i) (lv n) : Fin (n+1) → ℕ → Q) = fun i : Fin (n+1) => lv i := by
      funext i; induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [tF, tr_Al, e]
    refine forall_congr' fun m => hf fun i => ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.val_last]; rw [show n + 1 - 1 - n = 0 by omega, L_zero]; rfl
    | cast i => simp only [Fin.snoc_castSucc, Fin.val_castSucc]; rw [show n + 1 - 1 - (i : ℕ) = (n - 1 - i) + 1 by omega, L_succ, cn_succ]; exact h i
/-- **The code of φ is true if and only if φ is true in ℕ.** -/
theorem tr_co (v : Q → ℕ) (φ : Form) : Tr v β0 (co φ) ↔ Formula.Realize φ fun a => v (L a) := by
  have e : (fun i : Fin 0 => (lv i : ℕ → Q)) = fun i => i.elim0 := funext fun i => i.elim0
  have := tr_tF v φ (W := default) (β := β0) fun i => i.elim0
  rw [e] at this
  unfold co Formula.Realize
  convert this
/-- **What PAT derives as the code of a formula φ is true in ℕ**, in the sense of mathlib. -/
theorem co_true {φ : Form} {d : Q} (h : Der d) (k : ∀ X, Mem X (need d) → X = co φ) (w : ℕ → ℕ) : Formula.Realize φ w := by
  obtain ⟨X, m, x⟩ := der_true h (fun a => w a)
  rw [k X m, tr_co] at x
  have e : (fun a : ℕ => w (L a : Q)) = w := funext fun a => congrArg w (L_std a)
  rwa [e] at x
end LogicUnity.CrossRepo.WeakBase.Gtz.Std
