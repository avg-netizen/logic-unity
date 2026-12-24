import LogicUnity.CrossRepo.RoadWeakBaseGtsHilSen
import LogicUnity.CrossRepo.RoadWeakBaseGtzStdTru

/-!
# WEAK BASE, S and the usual system on ℕ: what is derived is true for all sets of numbers

The model is `standard`, that is ℕ with all sets; its numbers are `Q`. Set variables range over **all** subsets of ℕ.

* `Tr v V β γ A`: the formula A of S is true; v and V are the values of the free variables, β and γ those of the bound ones. `tr_Eq` to `tr_Es`: one clause for each sign; `sv_fX`, `sv_bX`, `sv_Cm`: the set that a set variable or a set term {x : A} stands for.
* `tr_agree`: only the values of the variables that occur matter. `tr_ins`, `tr_insX`: a term, a set variable or a set term in place of a variable. `tr_ng`: negation.
* **`der_true`: if `Der d`, then for all v, V some formula of the end sequent is true.**
* `Th v V β γ A`: the same for a usual formula, with its own clauses (`th_Fa` to `th_As`): ⊥ is false, → is "if … then". `th_tr`: the translation to S has the same truth value.
* **`hder_true`: if `HDer d`, then `fml d` is true for all v, V**, in the sense of `Th`. `not_one`: so 0 = S0 is not derivable in the usual system.
* `sSent_nat`, `u2Sent_nat`: the sentences of `RoadWeakBaseGtsSen` and `RoadWeakBaseGtsHilSen` are true on ℕ.

Not in this file: a comparison of `HDer` with a system that is written down apart from the codes, as `pa_iff` does for the usual Peano arithmetic.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Q q_ind fix_ex vl_cst vl_fv vl_bv vl_Sc vl_Ad vl_Mu cn cn_zero cn_succ tm_rec)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std renaming vl → tmv
open LogicUnity.CrossRepo.WeakBase.Gts.Hil (ins_tm)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Truth -/

/-- The set M for the set variable 0, the others one further. -/
def cs (M : Set ℕ) (γ : Q → Set ℕ) : Q → Set ℕ := fun i => Nat.casesOn (motive := fun _ => Set ℕ) i M γ
@[simp] theorem cs_zero (M : Set ℕ) (γ : Q → Set ℕ) : cs M γ 0 = M := rfl
@[simp] theorem cs_succ (M : Set ℕ) (γ : Q → Set ℕ) (i : Q) : cs M γ (i + 1) = γ i := rfl

open Classical in
/-- The set that X stands for; P says which numbers x satisfy A in {x : A}. -/
def svT (P : (Q → ℕ) → Prop) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (X : Q) : Set ℕ := if hd X = L 13 then V (p1 X) else if hd X = L 14 then γ (p1 X) else {m | P (cn m β)}
theorem p12_lt {A : Q} (A0 : A ≠ 0) : p1 (p2 A) < A := by
  by_cases c : p2 A = 0
  · rw [c]; exact ((hd_le _).trans (tl_le _)).trans_lt (pos_iff_ne_zero.mpr A0)
  · exact (p1_lt c).trans (p2_lt A0)
open Classical in
theorem tr_ex : ∃ F : (Q → ℕ) → (Q → Set ℕ) → Q → (Q → ℕ) → (Q → Set ℕ) → Prop, ∀ v V A β γ, F v V A β γ = if A = 0 then False else if hd A = L 6 then tmv v β (p1 A) = tmv v β (p2 A) else if hd A = L 7 then tmv v β (p1 A) ≠ tmv v β (p2 A) else
    if hd A = L 15 then tmv v β (p1 A) ∈ svT (fun β' => F v V (p1 (p2 A)) β' γ) V β γ (p2 A) else if hd A = L 16 then tmv v β (p1 A) ∉ svT (fun β' => F v V (p1 (p2 A)) β' γ) V β γ (p2 A) else
    if hd A = L 8 then F v V (p1 A) β γ ∧ F v V (p2 A) β γ else if hd A = L 9 then F v V (p1 A) β γ ∨ F v V (p2 A) β γ else if hd A = L 10 then ∀ m, F v V (p1 A) (cn m β) γ else if hd A = L 11 then ∃ m, F v V (p1 A) (cn m β) γ else
    if hd A = L 17 then ∀ M, F v V (p1 A) β (cs M γ) else if hd A = L 18 then ∃ M, F v V (p1 A) β (cs M γ) else False := by
  obtain ⟨F, e⟩ := fix_ex (γ := (Q → ℕ) → (Q → Set ℕ) → (Q → ℕ) → (Q → Set ℕ) → Prop) fun A f v V β γ => if h : A = 0 then False else if hd A = L 6 then tmv v β (p1 A) = tmv v β (p2 A) else if hd A = L 7 then tmv v β (p1 A) ≠ tmv v β (p2 A) else
    if hd A = L 15 then tmv v β (p1 A) ∈ svT (fun β' => f (p1 (p2 A)) (p12_lt h) v V β' γ) V β γ (p2 A) else if hd A = L 16 then tmv v β (p1 A) ∉ svT (fun β' => f (p1 (p2 A)) (p12_lt h) v V β' γ) V β γ (p2 A) else
    if hd A = L 8 then f (p1 A) (p1_lt h) v V β γ ∧ f (p2 A) (p2_lt h) v V β γ else if hd A = L 9 then f (p1 A) (p1_lt h) v V β γ ∨ f (p2 A) (p2_lt h) v V β γ else
    if hd A = L 10 then ∀ m, f (p1 A) (p1_lt h) v V (cn m β) γ else if hd A = L 11 then ∃ m, f (p1 A) (p1_lt h) v V (cn m β) γ else
    if hd A = L 17 then ∀ M, f (p1 A) (p1_lt h) v V β (cs M γ) else if hd A = L 18 then ∃ M, f (p1 A) (p1_lt h) v V β (cs M γ) else False
  refine ⟨fun v V A β γ => F A v V β γ, fun v V A β γ => (congrFun (congrFun (congrFun (congrFun (e A) v) V) β) γ).trans ?_⟩
  beta_reduce
  by_cases A0 : A = 0
  · rw [dif_pos A0, if_pos A0]
  · rw [dif_neg A0, if_neg A0]
/-- **A is true.** -/
def Tr (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (A : Q) : Prop := tr_ex.choose v V A β γ
/-- The set that X stands for. -/
def Sv (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (X : Q) : Set ℕ := svT (fun β' => Tr v V β' γ (p1 X)) V β γ X
open Classical in
theorem tr_def (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (A : Q) : Tr v V β γ A = if A = 0 then False else if hd A = L 6 then tmv v β (p1 A) = tmv v β (p2 A) else if hd A = L 7 then tmv v β (p1 A) ≠ tmv v β (p2 A) else
    if hd A = L 15 then tmv v β (p1 A) ∈ Sv v V β γ (p2 A) else if hd A = L 16 then tmv v β (p1 A) ∉ Sv v V β γ (p2 A) else
    if hd A = L 8 then Tr v V β γ (p1 A) ∧ Tr v V β γ (p2 A) else if hd A = L 9 then Tr v V β γ (p1 A) ∨ Tr v V β γ (p2 A) else if hd A = L 10 then ∀ m, Tr v V (cn m β) γ (p1 A) else if hd A = L 11 then ∃ m, Tr v V (cn m β) γ (p1 A) else
    if hd A = L 17 then ∀ M, Tr v V β (cs M γ) (p1 A) else if hd A = L 18 then ∃ M, Tr v V β (cs M γ) (p1 A) else False := tr_ex.choose_spec v V A β γ

section
variable (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (a s t X A B F : Q)
@[simp] theorem tr_Eq : Tr v V β γ (Eq' s t) ↔ tmv v β s = tmv v β t := by rw [tr_def]; simp
@[simp] theorem tr_Ne : Tr v V β γ (Ne' s t) ↔ tmv v β s ≠ tmv v β t := by rw [tr_def]; simp
@[simp] theorem tr_El : Tr v V β γ (El t X) ↔ tmv v β t ∈ Sv v V β γ X := by rw [tr_def]; simp
@[simp] theorem tr_Nl : Tr v V β γ (Nl t X) ↔ tmv v β t ∉ Sv v V β γ X := by rw [tr_def]; simp
@[simp] theorem tr_An : Tr v V β γ (An A B) ↔ Tr v V β γ A ∧ Tr v V β γ B := by rw [tr_def]; simp
@[simp] theorem tr_Or : Tr v V β γ (Or' A B) ↔ Tr v V β γ A ∨ Tr v V β γ B := by rw [tr_def]; simp
@[simp] theorem tr_Al : Tr v V β γ (Al F) ↔ ∀ m, Tr v V (cn m β) γ F := by rw [tr_def]; simp
@[simp] theorem tr_Ex : Tr v V β γ (Ex' F) ↔ ∃ m, Tr v V (cn m β) γ F := by rw [tr_def]; simp
/-- ∀X and ∃X are about all subsets of ℕ. -/
@[simp] theorem tr_As : Tr v V β γ (As F) ↔ ∀ M : Set ℕ, Tr v V β (cs M γ) F := by rw [tr_def]; simp
@[simp] theorem tr_Es : Tr v V β γ (Es F) ↔ ∃ M : Set ℕ, Tr v V β (cs M γ) F := by rw [tr_def]; simp
@[simp] theorem sv_fX : Sv v V β γ (fX a) = V a := by simp [Sv, svT]
@[simp] theorem sv_bX : Sv v V β γ (bX a) = γ a := by simp [Sv, svT]
@[simp] theorem sv_Cm : Sv v V β γ (Cm A) = {m | Tr v V (cn m β) γ A} := by simp [Sv, svT]
end

/-- Induction on formulas of S, for any property. -/
theorem w_rec {R : Q → Q → Q → Prop} (eq : ∀ k j s t, Tm k s → Tm k t → R k j (Eq' s t) ∧ R k j (Ne' s t)) (el : ∀ k j t X, Tm k t → St k j X → (∀ A, X = Cm A → R (k + 1) j A) → R k j (El t X) ∧ R k j (Nl t X))
    (an : ∀ k j A B, Fm k j A → Fm k j B → R k j A → R k j B → R k j (An A B) ∧ R k j (Or' A B)) (al : ∀ k j F, Fm (k + 1) j F → R (k + 1) j F → R k j (Al F) ∧ R k j (Ex' F))
    (as : ∀ k j F, Fm k (j + 1) F → R k (j + 1) F → R k j (As F) ∧ R k j (Es F)) {A k j : Q} : Fm k j A → R k j A := by
  refine q_ind (R := fun A => ∀ k j, Fm k j A → R k j A) (fun A ih k j w => ?_) A k j
  have A0 : A ≠ 0 := by rintro rfl; have w := w_iff.mp w; simp [WT, eq_comm (a := (0 : Q))] at w
  have i1 := ih _ (p1_lt A0)
  have i2 := ih _ (p2_lt A0)
  rcases w_iff.mp w with ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1⟩ | ⟨c, w1⟩
  · have := eq k j _ _ w1 w2; rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := el k j _ _ w1 w2 fun B b => by
      have e : p1 (p2 A) = B := by rw [b]; simp
      refine ih B (e ▸ p12_lt A0) _ _ ?_
      have w2 : St k j (p2 A) := w2
      rw [b] at w2; exact (sw_Cm.mp w2).2
    rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := an k j _ _ w1 w2 (i1 _ _ w1) (i2 _ _ w2); rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := al k j _ w1 (i1 _ _ w1); rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := as k j _ w1 (i1 _ _ w1); rcases c with c | c <;> rw [c]; exacts [this.1, this.2]

/-! ### Which values matter -/

theorem vl_agree {v v' β β' : Q → ℕ} {k t : Q} (h : Tm k t) : (∀ i, Oc (fv i) t → v i = v' i) → (∀ i, i < k → β i = β' i) → tmv v β t = tmv v' β' t := by
  refine tm_rec (R := fun t => (∀ i, Oc (fv i) t → v i = v' i) → (∀ i, i < k → β i = β' i) → tmv v β t = tmv v' β' t) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _; simp
  · intro a h _; simpa using h a (by simp)
  · intro i l _ g; simpa using g i l
  · intro t a h g; simp only [oc_Sc] at h; simp [a h g]
  · intro s t a b h g; simp only [oc_Ad] at h; simp [a (fun i o => h i (.inl o)) g, b (fun i o => h i (.inr o)) g]
  · intro s t a b h g; simp only [oc_Mu] at h; simp [a (fun i o => h i (.inl o)) g, b (fun i o => h i (.inr o)) g]
theorem cn_agree {β β' : Q → ℕ} {k : Q} (m : ℕ) (g : ∀ i, i < k → β i = β' i) : ∀ i, i < k + 1 → cn m β i = cn m β' i := by
  intro i l; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rfl
  · rw [cn_succ, cn_succ]; exact g i ((add_lt_add_iff_right 1).mp l)
theorem cs_agree {γ γ' : Q → Set ℕ} {k : Q} (M : Set ℕ) (g : ∀ i, i < k → γ i = γ' i) : ∀ i, i < k + 1 → cs M γ i = cs M γ' i := by
  intro i l; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rfl
  · rw [cs_succ, cs_succ]; exact g i ((add_lt_add_iff_right 1).mp l)
/-- **Only the values of the variables that occur matter**, and of the open places. -/
theorem tr_agree {v v' : Q → ℕ} {V V' : Q → Set ℕ} {k j A : Q} (h : Fm k j A) : ∀ {β β' : Q → ℕ} {γ γ' : Q → Set ℕ}, (∀ i, Oc (fv i) A → v i = v' i) → (∀ i, Oc (fX i) A → V i = V' i) → (∀ i, i < k → β i = β' i) → (∀ i, i < j → γ i = γ' i) →
    (Tr v V β γ A ↔ Tr v' V' β' γ' A) := by
  refine w_rec (R := fun k j A => ∀ {β β' : Q → ℕ} {γ γ' : Q → Set ℕ}, (∀ i, Oc (fv i) A → v i = v' i) → (∀ i, Oc (fX i) A → V i = V' i) → (∀ i, i < k → β i = β' i) → (∀ i, i < j → γ i = γ' i) → (Tr v V β γ A ↔ Tr v' V' β' γ' A)) ?_ ?_ ?_ ?_ ?_ h
  · intro k j s t hs ht
    constructor <;> intro β β' γ γ' o o' g g' <;> simp only [oc_Eq, oc_Ne] at o <;> simp only [tr_Eq, tr_Ne, vl_agree hs (fun i q => o i (.inl q)) g, vl_agree ht (fun i q => o i (.inr q)) g]
  · intro k j t X ht hX a
    have S {β β' : Q → ℕ} {γ γ' : Q → Set ℕ} (o : ∀ i, Oc (fv i) X → v i = v' i) (o' : ∀ i, Oc (fX i) X → V i = V' i) (g : ∀ i, i < k → β i = β' i) (g' : ∀ i, i < j → γ i = γ' i) : Sv v V β γ X = Sv v' V' β' γ' X := by
      rcases sw_cases hX with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, -, -⟩
      · simpa using o' x (by simp)
      · simpa using g' x l
      · rw [sv_Cm, sv_Cm]; ext m; exact a A rfl (fun i q => o i (oc_Cm.mpr q)) (fun i q => o' i (oc_Cm.mpr q)) (cn_agree m g) g'
    constructor <;> intro β β' γ γ' o o' g g' <;> simp only [oc_El, oc_Nl] at o o' <;>
      simp only [tr_El, tr_Nl, vl_agree ht (fun i q => o i (.inl q)) g, S (fun i q => o i (.inr q)) (fun i q => o' i (.inr q)) g g']
  · intro k j A B _ _ a b
    constructor <;> intro β β' γ γ' o o' g g' <;> simp only [oc_An, oc_Or] at o o' <;>
      simp only [tr_An, tr_Or, a (fun i q => o i (.inl q)) (fun i q => o' i (.inl q)) g g', b (fun i q => o i (.inr q)) (fun i q => o' i (.inr q)) g g']
  · intro k j F _ a
    constructor <;> intro β β' γ γ' o o' g g' <;> simp only [oc_Al, oc_Ex] at o o' <;> simp only [tr_Al, tr_Ex, a o o' (cn_agree _ g) g']
  · intro k j F _ a
    constructor <;> intro β β' γ γ' o o' g g' <;> simp only [oc_As, oc_Es] at o o' <;> simp only [tr_As, tr_Es, a o o' g (cs_agree _ g')]

/-! ### Something in place of a variable -/

open Classical in
theorem vl_ins {v β : Q → ℕ} {s k K t : Q} (h : Tm K t) : tmv v β (ins false s k t) = tmv v (Function.update β k (tmv v β s)) t := by
  refine tm_rec (R := fun t => tmv v β (ins false s k t) = tmv v (Function.update β k (tmv v β s)) t) (by simp) (by simp) (fun i _ => ?_) ?_ ?_ ?_ h
  · by_cases e : i = k
    · rw [ins_bv, if_pos e, e, vl_bv, Function.update_self]
    · rw [ins_bv, if_neg e, vl_bv, vl_bv, Function.update_of_ne e]
  · intro t h; simp [h]
  · intro s t h k; simp [h, k]
  · intro s t h k; simp [h, k]
open Classical in
theorem cs_update (m c : Set ℕ) (β : Q → Set ℕ) (k : Q) : Function.update (cs m β) (k+1) c = cs m (Function.update β k c) := by
  funext i
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [Function.update_of_ne (RCA0.succ_ne_zero k).symm]; rfl
  · by_cases e : i = k
    · rw [e, Function.update_self, cs_succ, Function.update_self]
    · rw [Function.update_of_ne fun q => e (RCA0.succ_inj _ _ q), cs_succ, cs_succ, Function.update_of_ne e]
theorem tr_ng {v : Q → ℕ} {V : Q → Set ℕ} {k j A : Q} (h : Fm k j A) : ∀ (β : Q → ℕ) (γ : Q → Set ℕ), Tr v V β γ (ng A) ↔ ¬ Tr v V β γ A := by
  refine w_rec (R := fun _ _ A => ∀ (β : Q → ℕ) (γ : Q → Set ℕ), Tr v V β γ (ng A) ↔ ¬ Tr v V β γ A) ?_ ?_ ?_ ?_ ?_ h
  · intro k j s t _ _; simp
  · intro k j t X _ _ _; simp
  · intro k j A B _ _ a b; constructor <;> intro β γ <;> simp only [ng_An, ng_Or, tr_An, tr_Or, a, b] <;> tauto
  · intro k j F _ a; constructor <;> intro β γ <;> simp only [ng_Al, ng_Ex, tr_Al, tr_Ex, a, not_forall, not_exists]
  · intro k j F _ a; constructor <;> intro β γ <;> simp only [ng_As, ng_Es, tr_As, tr_Es, a, not_forall, not_exists]
open Classical in
/-- **A term in place of a number variable.** -/
theorem tr_ins {v : Q → ℕ} {V : Q → Set ℕ} {s K J A : Q} (hs : Tm 0 s) (h : Fm K J A) : ∀ (β : Q → ℕ) (γ : Q → Set ℕ) (k : Q), Tr v V β γ (ins false s k A) ↔ Tr v V (Function.update β k (tmv v β s)) γ A := by
  have q : ∀ (β : Q → ℕ) (k : Q) (m : ℕ), Function.update (cn m β) (k+1) (tmv v (cn m β) s) = cn m (Function.update β k (tmv v β s)) := fun β k m => by
    rw [Gtz.Std.cn_update, vl_agree hs (fun _ _ => rfl) fun i l => absurd l (RCA0.not_lt_zero i)]
  refine w_rec (R := fun _ _ A => ∀ (β : Q → ℕ) (γ : Q → Set ℕ) (k : Q), Tr v V β γ (ins false s k A) ↔ Tr v V (Function.update β k (tmv v β s)) γ A) ?_ ?_ ?_ ?_ ?_ h
  · intro k j s t h h'; constructor <;> intro β γ i <;> simp [vl_ins h, vl_ins h']
  · intro k j t X h hX a
    have S (β : Q → ℕ) (γ : Q → Set ℕ) (i : Q) : Sv v V β γ (ins false s i X) = Sv v V (Function.update β i (tmv v β s)) γ X := by
      rcases sw_cases hX with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, -, -⟩
      · simp
      · simp
      · rw [ins_Cm, sv_Cm, sv_Cm]; ext m; exact (a A rfl _ _ _).trans (by rw [ic_n3, q]; rfl)
    constructor <;> intro β γ i <;> simp only [ins_El, ins_Nl, tr_El, tr_Nl, vl_ins h, S]
  · intro k j A B _ _ a b; constructor <;> intro β γ i <;> simp only [ins_An, ins_Or, tr_An, tr_Or, a, b]
  · intro k j F _ a; constructor <;> intro β γ i <;> simp only [ins_Al, ins_Ex, tr_Al, tr_Ex, a, ic_n1, ic_n2, q]
  · intro k j F _ a; constructor <;> intro β γ i <;> simp only [ins_As, ins_Es, tr_As, tr_Es, a, ic_n4, ic_n5, _root_.add_zero]
theorem sv_closed {v : Q → ℕ} {V : Q → Set ℕ} {T : Q} (hT : St 0 0 T) (β β' : Q → ℕ) (γ γ' : Q → Set ℕ) : Sv v V β γ T = Sv v V β' γ' T := by
  have n {i : Q} (l : i < 0) {P : Prop} : P := absurd l (RCA0.not_lt_zero i)
  rcases sw_cases hT with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, -, w⟩
  · simp
  · exact n l
  · rw [sv_Cm, sv_Cm]; ext m
    exact tr_agree w (fun _ _ => rfl) (fun _ _ => rfl) (cn_agree m fun i l => n l) fun i l => n l
open Classical in
/-- **A set variable or a set term in place of a set variable.** -/
theorem tr_insX {v : Q → ℕ} {V : Q → Set ℕ} {T K J A : Q} (hT : St 0 0 T) (h : Fm K J A) : ∀ (β : Q → ℕ) (γ : Q → Set ℕ) (k : Q), Tr v V β γ (ins true T k A) ↔ Tr v V β (Function.update γ k (Sv v V β γ T)) A := by
  have q : ∀ (β : Q → ℕ) (γ : Q → Set ℕ) (k : Q) (m : ℕ), Sv v V (cn m β) γ T = Sv v V β γ T := fun β γ k m => sv_closed hT _ _ _ _
  have q' : ∀ (β : Q → ℕ) (γ : Q → Set ℕ) (k : Q) (M : Set ℕ), Function.update (cs M γ) (k+1) (Sv v V β (cs M γ) T) = cs M (Function.update γ k (Sv v V β γ T)) := fun β γ k M => by rw [cs_update, sv_closed hT β β (cs M γ) γ]
  refine w_rec (R := fun _ _ A => ∀ (β : Q → ℕ) (γ : Q → Set ℕ) (k : Q), Tr v V β γ (ins true T k A) ↔ Tr v V β (Function.update γ k (Sv v V β γ T)) A) ?_ ?_ ?_ ?_ ?_ h
  · intro k j s t h h'; constructor <;> intro β γ i <;> simp [ins_tm h, ins_tm h']
  · intro k j t X h hX a
    have S (β : Q → ℕ) (γ : Q → Set ℕ) (i : Q) : Sv v V β γ (ins true T i X) = Sv v V β (Function.update γ i (Sv v V β γ T)) X := by
      rcases sw_cases hX with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, -, -⟩
      · simp
      · rw [ins_bX, sv_bX]; split_ifs with c
        · rw [c, Function.update_self]
        · rw [Function.update_of_ne c, sv_bX]
      · rw [ins_Cm, sv_Cm, sv_Cm]; ext m; exact (a A rfl _ _ _).trans (by rw [ic_s3, _root_.add_zero, q β γ 0]; rfl)
    constructor <;> intro β γ i <;> simp only [ins_El, ins_Nl, tr_El, tr_Nl, ins_tm h, S]
  · intro k j A B _ _ a b; constructor <;> intro β γ i <;> simp only [ins_An, ins_Or, tr_An, tr_Or, a, b]
  · intro k j F _ a; constructor <;> intro β γ i <;> simp only [ins_Al, ins_Ex, tr_Al, tr_Ex, a, ic_s1, ic_s2, _root_.add_zero, q β γ 0]
  · intro k j F _ a; constructor <;> intro β γ i <;> simp only [ins_As, ins_Es, tr_As, tr_Es, a, ic_s4, ic_s5, q']

/-! ### What S derives is true -/

open LogicUnity.CrossRepo.WeakBase.Gtz.Std (β0 upd0)
/-- The bound set variables at the outside. -/
def γ0 : Q → Set ℕ := fun _ => ∅
open Classical in
theorem updS (M : Set ℕ) : Function.update γ0 0 M = cs M γ0 := by
  funext i; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (RCA0.succ_ne_zero i)]; rfl
/-- Every axiom of arithmetic is true. -/
theorem ax_true {j s t u w : Q} (h : Ix j) (v : Q → ℕ) (V : Q → Set ℕ) : ∃ X, Mem X (axl j s t u w) ∧ Tr v V β0 γ0 X := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [axl, or_and_right, exists_or]
  all_goals grind
section
variable {v : Q → ℕ} {V : Q → Set ℕ} {a t T A F X : Q}
/-- The instances of a formula with one open place. -/
theorem tr_i (ht : Tm 0 t) (f : Fm (0 + 1) 0 A) : Tr v V β0 γ0 (ins false t 0 A) ↔ Tr v V (cn (tmv v β0 t) β0) γ0 A := by classical rw [tr_ins ht f, upd0]
theorem tr_iX (hT : St 0 0 T) (f : Fm 0 (0 + 1) F) : Tr v V β0 γ0 (ins true T 0 F) ↔ Tr v V β0 (cs (Sv v V β0 γ0 T) γ0) F := by classical rw [tr_insX hT f, updS]
open Classical in
/-- A new value for a variable that does not occur. -/
theorem tr_oc {k j : Q} {m : ℕ} {β : Q → ℕ} {γ : Q → Set ℕ} (f : Fm k j A) (o : ¬ Oc (fv a) A) : Tr (Function.update v a m) V β γ A ↔ Tr v V β γ A :=
  tr_agree f (fun i h => Function.update_of_ne (fun e : i = a => o (e ▸ h)) _ _) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
open Classical in
theorem tr_ocX {k j : Q} {M : Set ℕ} {β : Q → ℕ} {γ : Q → Set ℕ} (f : Fm k j A) (o : ¬ Oc (fX a) A) : Tr v (Function.update V a M) β γ A ↔ Tr v V β γ A :=
  tr_agree f (fun _ _ => rfl) (fun i h => Function.update_of_ne (fun e : i = a => o (e ▸ h)) _ _) (fun _ _ => rfl) fun _ _ => rfl
end

theorem ax_fm {j s t u w X : Q} (h : Ix j) (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (hw : Tm 0 w) (m : Mem X (axl j s t u w)) : Fm 0 0 X := by
  have E {a b : Q} (h : Tm 0 a) (k : Tm 0 b) : Fm 0 0 (Eq' a b) := w_Eq.mpr ⟨h, k⟩
  have N {a b : Q} (h : Tm 0 a) (k : Tm 0 b) : Fm 0 0 (Ne' a b) := w_Ne.mpr ⟨h, k⟩
  have z : Tm 0 (cst 0 : Q) := tm_zero
  have S {a : Q} (h : Tm 0 a) : Tm 0 (Sc a) := tm_Sc.mpr h
  have A {a b : Q} (h : Tm 0 a) (k : Tm 0 b) : Tm 0 (Ad a b) := tm_Ad.mpr ⟨h, k⟩
  have M {a b : Q} (h : Tm 0 a) (k : Tm 0 b) : Tm 0 (Mu a b) := tm_Mu.mpr ⟨h, k⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [axl, -w_Eq, -w_Ne] at m
  · rcases m with rfl | rfl; exacts [E hs ht, N hs ht]
  · rw [m]; exact E hs hs
  · rcases m with rfl | rfl | rfl; exacts [N hs ht, N hs hu, E ht hu]
  · rcases m with rfl | rfl; exacts [N hs ht, E (S hs) (S ht)]
  · rcases m with rfl | rfl | rfl; exacts [N hs ht, N hu hw, E (A hs hu) (A ht hw)]
  · rcases m with rfl | rfl | rfl; exacts [N hs ht, N hu hw, E (M hs hu) (M ht hw)]
  · rw [m]; exact N (S hs) z
  · rcases m with rfl | rfl; exacts [N (S hs) (S ht), E hs ht]
  · rw [m]; exact E (A ht z) ht
  · rw [m]; exact E (A ht (S hu)) (S (A ht hu))
  · rw [m]; exact E (M ht z) z
  · rw [m]; exact E (M ht (S hu)) (A (M ht hu) ht)
/-- **Every member of the end sequent of a derivation is a formula.** -/
theorem need_fm {d : Q} : Der d → ∀ X, Mem X (need d) → Fm 0 0 X := by
  refine q_ind (R := fun d => Der d → ∀ X, Mem X (need d) → Fm 0 0 X) (fun d ih h X m => ?_) d
  have l4 : ∀ {j a b c e f}, d = dn j a b c e f → e < d := fun {j a b c e f} g => by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, d = dn j a b c e f → f < d := fun {j a b c e f} g => by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  rcases der_cases h with ⟨j, s, t, u, w, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨A, t, e, g⟩ | ⟨A, a, e, g⟩ | ⟨A, a, t, e, f, g⟩ | ⟨C, e, f, g⟩ | ⟨s, t, Y, g⟩ | ⟨A, t, e, g⟩ | ⟨A, t, e, g⟩ | ⟨F, T, e, g⟩ | ⟨F, a, e, g⟩ <;> rw [g] at h m
  · obtain ⟨h, hs, ht, hu, hw⟩ := der_ax.mp h
    rw [need_ax] at m; exact ax_fm h hs ht hu hw m
  · obtain ⟨-, k, h⟩ := der_or.mp h
    rcases need_or.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]
  · obtain ⟨k, h, h'⟩ := der_and.mp h
    rcases need_and.mp m with rfl | ⟨m, -⟩ | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m, ih f (l5 g) h' X m]
  · obtain ⟨k, -, h⟩ := der_ex.mp h
    rcases need_exi.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]
  · obtain ⟨k, h, -⟩ := der_all.mp h
    rcases need_all.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]
  · obtain ⟨k, ht, h, h', -⟩ := der_ind.mp h
    rcases need_ind.mp m with rfl | ⟨m, -⟩ | ⟨m, -⟩; exacts [fm_ins0 ht k, ih e (l4 g) h X m, ih f (l5 g) h' X m]
  · obtain ⟨-, h, h'⟩ := der_cut.mp h
    rcases need_cut.mp m with ⟨m, -⟩ | ⟨m, -⟩; exacts [ih e (l4 g) h X m, ih f (l5 g) h' X m]
  · obtain ⟨hs, ht, hY⟩ := der_xs.mp h
    rcases need_xs.mp m with rfl | rfl | rfl; exacts [w_Ne.mpr ⟨hs, ht⟩, w_Nl.mpr ⟨hs, hY⟩, w_El.mpr ⟨ht, hY⟩]
  · obtain ⟨k, h⟩ := der_me.mp h
    rcases need_me.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]
  · obtain ⟨k, h⟩ := der_nm.mp h
    rcases need_nm.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]
  · obtain ⟨k, -, h⟩ := der_es.mp h
    rcases need_es.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]
  · obtain ⟨k, h, -⟩ := der_as.mp h
    rcases need_as.mp m with rfl | ⟨m, -⟩; exacts [k, ih e (l4 g) h X m]

open Classical in
/-- **What S derives is true**: for all numbers and all sets of numbers as values of the free variables some formula of the end sequent is true. -/
theorem der_true {d : Q} : Der d → ∀ (v : Q → ℕ) (V : Q → Set ℕ), ∃ X, Mem X (need d) ∧ Tr v V β0 γ0 X := by
  refine q_ind (R := fun d => Der d → ∀ (v : Q → ℕ) (V : Q → Set ℕ), ∃ X, Mem X (need d) ∧ Tr v V β0 γ0 X) (fun d ih h v V => ?_) d
  have l4 : ∀ {j a b c e f}, d = dn j a b c e f → e < d := fun {j a b c e f} g => by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, d = dn j a b c e f → f < d := fun {j a b c e f} g => by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  rcases der_cases h with ⟨j, s, t, u, w, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨A, t, e, g⟩ | ⟨A, a, e, g⟩ | ⟨A, a, t, e, f, g⟩ | ⟨C, e, f, g⟩ | ⟨s, t, Y, g⟩ | ⟨A, t, e, g⟩ | ⟨A, t, e, g⟩ | ⟨F, T, e, g⟩ | ⟨F, a, e, g⟩ <;> rw [g] at h ⊢
  · rw [need_ax]; exact ax_true (der_ax.mp h).1 v V
  · obtain ⟨-, -, h⟩ := der_or.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    by_cases q : X = if i = 0 then A else B
    · refine ⟨_, need_or.mpr (.inl rfl), (tr_Or _ _ _ _ _ _).mpr ?_⟩
      split_ifs at q
      exacts [.inl (q ▸ x), .inr (q ▸ x)]
    · exact ⟨X, need_or.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨-, h, k⟩ := der_and.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    obtain ⟨Y, n, y⟩ := ih f (l5 g) k v V
    by_cases q : X = A
    · by_cases r : Y = B
      · exact ⟨_, need_and.mpr (.inl rfl), (tr_An _ _ _ _ _ _).mpr ⟨q ▸ x, r ▸ y⟩⟩
      · exact ⟨Y, need_and.mpr (.inr (.inr ⟨n, r⟩)), y⟩
    · exact ⟨X, need_and.mpr (.inr (.inl ⟨m, q⟩)), x⟩
  · obtain ⟨F, ht, h⟩ := der_ex.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    by_cases q : X = ins false t 0 A
    · refine ⟨_, need_exi.mpr (.inl rfl), (tr_Ex _ _ _ _ _).mpr ⟨tmv v β0 t, ?_⟩⟩
      rwa [q, tr_i ht (w_Ex.mp F)] at x
    · exact ⟨X, need_exi.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨F, h, oA, o⟩ := der_all.mp h
    have F := w_Al.mp F
    by_cases T : Tr v V β0 γ0 (Al A)
    · exact ⟨_, need_all.mpr (.inl rfl), T⟩
    obtain ⟨c, T⟩ := not_forall.mp (mt (tr_Al _ _ _ _ _).mpr T)
    obtain ⟨X, m, x⟩ := ih e (l4 g) h (Function.update v a c) V
    by_cases q : X = ins false (fv a) 0 A
    · rw [q, tr_i tm_fv F, vl_fv, Function.update_self, tr_oc F oA] at x
      exact absurd x T
    · exact ⟨X, need_all.mpr (.inr ⟨m, q⟩), (tr_oc (need_fm h X m) (o X m q)).mp x⟩
  · obtain ⟨F, ht, h, k, oA, o⟩ := der_ind.mp h
    have F : Fm (0 + 1) 0 A := by rwa [_root_.zero_add]
    by_contra T
    have T : ∀ X, Mem X (need (dInd A a t e f)) → ¬ Tr v V β0 γ0 X := fun X m x => T ⟨X, m, x⟩
    have P : ∀ c, Tr v V (cn c β0) γ0 A := by
      intro c
      induction c with
      | zero =>
        obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
        by_cases q : X = ins false (cst 0) 0 A
        · rwa [q, tr_i tm_zero F, vl_cst] at x
        · exact absurd x (T X (need_ind.mpr (.inr (.inl ⟨m, q⟩))))
      | succ c ic =>
        obtain ⟨X, m, x⟩ := ih f (l5 g) k (Function.update v a c) V
        by_cases q : X = ng (ins false (fv a) 0 A)
        · rw [q, tr_ng (fm_ins (tm_fv (a := a)) F), tr_i tm_fv F, vl_fv, Function.update_self, tr_oc F oA] at x
          exact absurd ic x
        by_cases r : X = ins false (Sc (fv a)) 0 A
        · rwa [r, tr_i (tm_Sc.mpr tm_fv) F, vl_Sc, vl_fv, Function.update_self, tr_oc F oA] at x
        · exact absurd ((tr_oc (need_fm k X m) (o X m q r)).mp x) (T X (need_ind.mpr (.inr (.inr ⟨m, q, r⟩))))
    refine T _ (need_ind.mpr (.inl rfl)) ?_
    rw [tr_i ht F]
    exact P _
  · obtain ⟨F, h, k⟩ := der_cut.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    obtain ⟨Y, n, y⟩ := ih f (l5 g) k v V
    by_cases q : X = C
    · refine ⟨Y, need_cut.mpr (.inr ⟨n, fun r => ?_⟩), y⟩
      exact (tr_ng F _ _).mp (r ▸ y) (q ▸ x)
    · exact ⟨X, need_cut.mpr (.inl ⟨m, q⟩), x⟩
  · by_cases c : tmv v β0 s = tmv v β0 t
    · by_cases c' : tmv v β0 s ∈ Sv v V β0 γ0 Y
      · exact ⟨_, need_xs.mpr (.inr (.inr rfl)), (tr_El _ _ _ _ _ _).mpr (c ▸ c')⟩
      · exact ⟨_, need_xs.mpr (.inr (.inl rfl)), (tr_Nl _ _ _ _ _ _).mpr c'⟩
    · exact ⟨_, need_xs.mpr (.inl rfl), (tr_Ne _ _ _ _ _ _).mpr c⟩
  · obtain ⟨F, h⟩ := der_me.mp h
    obtain ⟨ht, hA⟩ := w_El.mp F
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    by_cases q : X = ins false t 0 A
    · refine ⟨_, need_me.mpr (.inl rfl), ?_⟩
      rw [tr_El, sv_Cm]; rwa [q, tr_i ht (sw_Cm.mp hA).2] at x
    · exact ⟨X, need_me.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨F, h⟩ := der_nm.mp h
    obtain ⟨ht, hA⟩ := w_Nl.mp F
    have hA := (sw_Cm.mp hA).2
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    by_cases q : X = ng (ins false t 0 A)
    · refine ⟨_, need_nm.mpr (.inl rfl), ?_⟩
      rw [tr_Nl, sv_Cm]; rwa [q, tr_ng (fm_ins ht hA), tr_i ht hA] at x
    · exact ⟨X, need_nm.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨f, hT, h⟩ := der_es.mp h
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v V
    by_cases q : X = ins true T 0 F
    · refine ⟨_, need_es.mpr (.inl rfl), (tr_Es _ _ _ _ _).mpr ⟨Sv v V β0 γ0 T, ?_⟩⟩
      rwa [q, tr_iX hT (w_Es.mp f)] at x
    · exact ⟨X, need_es.mpr (.inr ⟨m, q⟩), x⟩
  · obtain ⟨f, h, oA, o⟩ := der_as.mp h
    have f := w_As.mp f
    by_cases T : Tr v V β0 γ0 (As F)
    · exact ⟨_, need_as.mpr (.inl rfl), T⟩
    obtain ⟨c, T⟩ := not_forall.mp (mt (tr_As _ _ _ _ _).mpr T)
    obtain ⟨X, m, x⟩ := ih e (l4 g) h v (Function.update V a c)
    by_cases q : X = ins true (fX a) 0 F
    · rw [q, tr_iX (sw_fX.mpr rfl) f, sv_fX, Function.update_self, tr_ocX f oA] at x
      exact absurd x T
    · exact ⟨X, need_as.mpr (.inr ⟨m, q⟩), (tr_ocX (need_fm h X m) (o X m q)).mp x⟩

/-! ### The usual system -/

open LogicUnity.CrossRepo.WeakBase.Gts.Hil (Hf Fa Im Vb HDer fml tr Eqv cax)
open Classical in
/-- The value of a set variable. -/
def vb (V γ : Q → Set ℕ) (X : Q) : Set ℕ := if hd X = L 13 then V (p1 X) else γ (p1 X)
open Classical in
theorem th_ex : ∃ F : Q → (Q → ℕ) → (Q → Set ℕ) → (Q → ℕ) → (Q → Set ℕ) → Prop, ∀ A v V β γ, F A v V β γ = if A = 0 then False else if hd A = L 6 then tmv v β (p1 A) = tmv v β (p2 A) else if hd A = L 15 then tmv v β (p1 A) ∈ vb V γ (p2 A) else
    if hd A = L 9 then (F (p1 A) v V β γ → F (p2 A) v V β γ) else if hd A = L 10 then ∀ m, F (p1 A) v V (cn m β) γ else if hd A = L 17 then ∀ M, F (p1 A) v V β (cs M γ) else False := by
  obtain ⟨F, e⟩ := fix_ex (γ := (Q → ℕ) → (Q → Set ℕ) → (Q → ℕ) → (Q → Set ℕ) → Prop) fun A f v V β γ => if h : A = 0 then False else if hd A = L 6 then tmv v β (p1 A) = tmv v β (p2 A) else if hd A = L 15 then tmv v β (p1 A) ∈ vb V γ (p2 A) else
    if hd A = L 9 then (f (p1 A) (p1_lt h) v V β γ → f (p2 A) (p2_lt h) v V β γ) else if hd A = L 10 then ∀ m, f (p1 A) (p1_lt h) v V (cn m β) γ else if hd A = L 17 then ∀ M, f (p1 A) (p1_lt h) v V β (cs M γ) else False
  refine ⟨F, fun A v V β γ => (congrFun (congrFun (congrFun (congrFun (e A) v) V) β) γ).trans ?_⟩
  beta_reduce
  by_cases A0 : A = 0
  · rw [dif_pos A0, if_pos A0]
  · rw [dif_neg A0, if_neg A0]
/-- **The usual formula A is true**; ∀X is about all subsets of ℕ. -/
def Th (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (A : Q) : Prop := th_ex.choose A v V β γ
open Classical in
theorem th_def (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (A : Q) : Th v V β γ A = if A = 0 then False else if hd A = L 6 then tmv v β (p1 A) = tmv v β (p2 A) else if hd A = L 15 then tmv v β (p1 A) ∈ vb V γ (p2 A) else
    if hd A = L 9 then (Th v V β γ (p1 A) → Th v V β γ (p2 A)) else if hd A = L 10 then ∀ m, Th v V (cn m β) γ (p1 A) else if hd A = L 17 then ∀ M, Th v V β (cs M γ) (p1 A) else False := th_ex.choose_spec A v V β γ
section
variable (v : Q → ℕ) (V : Q → Set ℕ) (β : Q → ℕ) (γ : Q → Set ℕ) (a s t A B F : Q)
/-- **The clauses.** -/
@[simp] theorem th_Fa : ¬ Th v V β γ Fa := by rw [th_def]; simp
@[simp] theorem th_Eq : Th v V β γ (Eq' s t) ↔ tmv v β s = tmv v β t := by rw [th_def]; simp
@[simp] theorem th_fX : Th v V β γ (El t (fX a)) ↔ tmv v β t ∈ V a := by rw [th_def]; simp [vb]
@[simp] theorem th_bX : Th v V β γ (El t (bX a)) ↔ tmv v β t ∈ γ a := by rw [th_def]; simp [vb]
@[simp] theorem th_Im : Th v V β γ (Im A B) ↔ (Th v V β γ A → Th v V β γ B) := by rw [th_def]; simp
@[simp] theorem th_Al : Th v V β γ (Al F) ↔ ∀ m, Th v V (cn m β) γ F := by rw [th_def]; simp
@[simp] theorem th_As : Th v V β γ (As F) ↔ ∀ M : Set ℕ, Th v V β (cs M γ) F := by rw [th_def]; simp
/-- ↔ and the comprehension axiom say what they should: some set M has as members the numbers with A. -/
theorem th_Eqv : Th v V β γ (Eqv A B) ↔ (Th v V β γ A ↔ Th v V β γ B) := by simp; tauto
theorem th_Nt : Th v V β γ (Im A Fa) ↔ ¬ Th v V β γ A := by rw [th_Im]; exact ⟨fun h a => th_Fa _ _ _ _ (h a), fun h a => absurd a h⟩
theorem th_cax : Th v V β γ (cax A) ↔ ∃ M : Set ℕ, ∀ m, m ∈ M ↔ Th v V (cn m β) (cs M γ) A := by
  rw [cax, th_Nt, th_As, not_forall]; refine exists_congr fun M => ?_
  rw [th_Nt, not_not, th_Al]; refine forall_congr' fun m => ?_
  rw [th_Eqv, th_bX, vl_bv, cn_zero, cs_zero]
end
/-- Induction on usual formulas, for any property. -/
theorem hf_rec {R : Q → Q → Q → Prop} (N : ∀ K J, R Fa K J) (E : ∀ s t K J, Tm K s → Tm K t → R (Eq' s t) K J) (M : ∀ t Y K J, Tm K t → Vb J Y → R (El t Y) K J) (O : ∀ A B K J, Hf K J A → Hf K J B → R A K J → R B K J → R (Im A B) K J)
    (U : ∀ F K J, Hf (K+1) J F → R F (K+1) J → R (Al F) K J) (W : ∀ F K J, Hf K (J+1) F → R F K (J+1) → R (As F) K J) {x K J : Q} : Hf K J x → R x K J := by
  refine q_ind (R := fun x => ∀ K J, Hf K J x → R x K J) (fun x ih K J h => ?_) x K J
  have l1 : x ≠ 0 → p1 x < x := p1_lt
  have l2 : x ≠ 0 → p2 x < x := p2_lt
  rcases Hil.hf_iff.mp h with e | ⟨e, h, k⟩ | ⟨e, h, k⟩ | ⟨e, h, k⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> have t0 : x ≠ 0 := (by rw [e]; exact nd_ne _ _ _)
  · rw [e]; exact N _ _
  · rw [e]; exact E _ _ _ _ h k
  · rw [e]; exact M _ _ _ _ h k
  · rw [e]; exact O _ _ _ _ h k (ih _ (l1 t0) _ _ h) (ih _ (l2 t0) _ _ k)
  · rw [e]; exact U _ _ _ h (ih _ (l1 t0) _ _ h)
  · rw [e]; exact W _ _ _ h (ih _ (l1 t0) _ _ h)
/-- **The translation to S keeps the truth value.** -/
theorem th_tr {v : Q → ℕ} {V : Q → Set ℕ} {K J A : Q} (h : Hf K J A) : ∀ (β : Q → ℕ) (γ : Q → Set ℕ), Tr v V β γ (tr A) ↔ Th v V β γ A := by
  refine hf_rec (R := fun A _ _ => ∀ (β : Q → ℕ) (γ : Q → Set ℕ), Tr v V β γ (tr A) ↔ Th v V β γ A) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ β γ; rw [Hil.tr_Fa, tr_Ne]; exact iff_of_false (fun h => h rfl) (th_Fa _ _ _ _)
  · intro s t _ _ a b β γ; rw [Hil.tr_Eq a b, tr_Eq, th_Eq]
  · intro t Y _ _ a b β γ; rw [Hil.tr_El a b, tr_El]
    rcases b with e | ⟨e, l⟩ <;> rw [e]
    · rw [sv_fX, th_fX]
    · rw [sv_bX, th_bX]
  · intro A B _ _ h _ a b β γ; rw [Hil.tr_Im, Hil.Ip, tr_Or, tr_ng (Hil.fm_tr h), th_Im, a, b, imp_iff_not_or]
  · intro F _ _ _ a β γ; rw [Hil.tr_Al, tr_Al, th_Al]; exact forall_congr' fun _ => a _ _
  · intro F _ _ _ a β γ; rw [Hil.tr_As, tr_As, th_As]; exact forall_congr' fun _ => a _ _
/-- **What the usual system derives is true in ℕ**, for all numbers and all sets of numbers as values of the free variables. -/
theorem hder_true {d : Q} (h : HDer d) (v : Q → ℕ) (V : Q → Set ℕ) : Th v V β0 γ0 (fml d) := by
  obtain ⟨e, he, k⟩ := Hil.hder_der h
  obtain ⟨X, m, x⟩ := der_true he v V
  rw [k X m] at x
  exact (th_tr (Hil.hder_hf h) _ _).mp x
/-- Control: 0 = S0 is not derivable. -/
theorem not_one : ¬ ∃ d : Q, HDer d ∧ fml d = Eq' (cst 0) (Sc (cst 0)) := fun ⟨d, h, e⟩ => by
  have := hder_true h (fun _ => 0) (fun _ => ∅)
  rw [e, th_Eq] at this; simp at this
/-- **No derivation of S has the empty end sequent**: `sSent` is true on ℕ. This comes from `der_true` and uses no statement on notations. -/
theorem sSent_nat : Syn.Tru standard sSent := (tru_sSent _).mpr fun ⟨_, h, e⟩ => by
  obtain ⟨X, m, -⟩ := der_true h (fun _ => 0) (fun _ => ∅)
  rw [e] at m; exact nil_iff.mp rfl X m
/-- **The usual system does not derive ⊥**: `u2Sent` is true on ℕ. -/
theorem u2Sent_nat : Syn.Tru standard Hil.u2Sent := (Hil.tru_u2Sent _).mpr fun ⟨_, h, e⟩ => th_Fa _ _ _ _ (e ▸ hder_true h (fun _ => 0) (fun _ => ∅))
end LogicUnity.CrossRepo.WeakBase.Gts.Std
