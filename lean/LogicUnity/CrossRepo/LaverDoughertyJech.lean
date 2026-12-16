import LogicUnity.CrossRepo.LaverFBridge
import LogicUnity.CrossRepo.AppDyadicCritical
import Proofs.III25.DyadicLD
import Proofs.III25.DyadicProjection
import Mathlib.Tactic

/-!
# LogicUnity.CrossRepo.LaverDoughertyJech

Full formalization of Dehornoy's `<_L`-trichotomy (Dougherty–Jech 1997, Theorem 2.3,
Lemmas 2.4, 2.7, 2.9, Proposition 2.8), the signature lemma (Lemma 4.3), and the
monogenic equivalences of **Dougherty–Jech Theorem 4.4** `(i) ↔ (iii) ↔ (iv) ↔ (v) ↔ (vi) ↔ (vii) ↔ (viii)`,
together with `WellFounded laverLevels.Prec` (closing the unformalized converse of
`LaverFBridge.laver_F_total_of_wf` in Component 12, A-R1003) and unbounded row-1 period
in the actual Laver tables `Proofs.III25.value (2 ^ n)`.

Note: `AppDyadicCritical.leveled_of_F` already proved `(vii) → (vi)` via `absorb`
(a semantic version of Lemma 2.7); here we prove the syntactic Lemma 2.7 in the free
monogenic LD algebra, Dehornoy's `∂`-confluence and trichotomy (Theorem 2.3), and the
full 9-way equivalence `dougherty_jech_4_4_tfae`. Clause `(ii)` (the two-operation
composition algebra `(P_∞, ·, ◦)` under `(LL)`) is not formalized here.
-/

namespace LogicUnity.CrossRepo.LaverDoughertyJech

open LogicUnity.CrossRepo.LaverFBridge
open Proofs.III25

/-! ## §1 Syntactic left-distributive rewriting on `LTerm` -/

/-- Recursive tree depth of a one-generator term (Dougherty–Jech Def. 2.6). -/
def depth : LTerm → ℕ
  | .gen => 0
  | .dot a b => max (depth a) (depth b) + 1

theorem depth_uL : ∀ k : ℕ, depth (uL k) = k
  | 0 => rfl
  | k + 1 => by simp [uL, depth, depth_uL k]

/-- One-step left-to-right left-distributive rewrite `a →_LD b`. -/
inductive LDStep : LTerm → LTerm → Prop
  | dist (a b c : LTerm) : LDStep (.dot a (.dot b c)) (.dot (.dot a b) (.dot a c))
  | left {a a' : LTerm} (b : LTerm) : LDStep a a' → LDStep (.dot a b) (.dot a' b)
  | right (a : LTerm) {b b' : LTerm} : LDStep b b' → LDStep (.dot a b) (.dot a b')

/-- Multi-step left-distributive rewrite `a →* b`. -/
abbrev LDReach : LTerm → LTerm → Prop := Relation.ReflTransGen LDStep

/-- Free left-distributive equivalence `a ≡_LD b`. -/
abbrev LDEq : LTerm → LTerm → Prop := Relation.EqvGen LDStep

theorem ldReach_dot_left {a a' : LTerm} (b : LTerm) (h : LDReach a a') :
    LDReach (.dot a b) (.dot a' b) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.left b step)

theorem ldReach_dot_right (a : LTerm) {b b' : LTerm} (h : LDReach b b') :
    LDReach (.dot a b) (.dot a b') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.right a step)

theorem ldReach_dot {a a' b b' : LTerm} (ha : LDReach a a') (hb : LDReach b b') :
    LDReach (.dot a b) (.dot a' b') :=
  (ldReach_dot_left b ha).trans (ldReach_dot_right a' hb)

theorem ldEq_of_reach {a b : LTerm} (h : LDReach a b) : LDEq a b := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)

theorem ldEq_dot_left {a a' : LTerm} (b : LTerm) (h : LDEq a a') :
    LDEq (.dot a b) (.dot a' b) := by
  induction h with
  | rel _ _ s => exact .rel _ _ (.left b s)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem ldEq_dot_right (a : LTerm) {b b' : LTerm} (h : LDEq b b') :
    LDEq (.dot a b) (.dot a b') := by
  induction h with
  | rel _ _ s => exact .rel _ _ (.right a s)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem ldEq_dot {a a' b b' : LTerm} (ha : LDEq a a') (hb : LDEq b b') :
    LDEq (.dot a b) (.dot a' b') :=
  .trans _ _ _ (ldEq_dot_left b ha) (ldEq_dot_right a' hb)

theorem not_ldStep_gen_left (b : LTerm) : ¬ LDStep .gen b := by
  intro h; cases h

theorem not_ldStep_gen_right (a : LTerm) : ¬ LDStep a .gen := by
  intro h; cases h

theorem not_ldStep_gen_dot_gen_left (b : LTerm) : ¬ LDStep (.dot .gen .gen) b := by
  intro h
  cases h with
  | left _ hs => exact not_ldStep_gen_left _ hs
  | right _ hs => exact not_ldStep_gen_left _ hs

theorem not_ldStep_gen_dot_gen_right (a : LTerm) : ¬ LDStep a (.dot .gen .gen) := by
  intro h
  cases h with
  | left _ hs => exact not_ldStep_gen_right _ hs
  | right _ hs => exact not_ldStep_gen_right _ hs

theorem ldEq_gen_dot_gen_iff {b : LTerm} : LDEq (.dot .gen .gen) b ↔ b = .dot .gen .gen := by
  constructor
  · intro h
    suffices ∀ x y, LDEq x y → (x = .dot .gen .gen ↔ y = .dot .gen .gen) from
      (this _ _ h).1 rfl
    intro x y hxy
    induction hxy with
    | rel u v s =>
      constructor
      · intro hu; subst hu; exact (not_ldStep_gen_dot_gen_left v s).elim
      · intro hv; subst hv; exact (not_ldStep_gen_dot_gen_right u s).elim
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl; exact .refl _

/-- Soundness of syntactic LD-equivalence in every finite Laver table `A_n`. -/
theorem evalL_eq_of_ldStep (n : ℕ) {a b : LTerm} (h : LDStep a b) :
    evalL n a = evalL n b := by
  induction h with
  | dist x y z =>
    obtain ⟨hx1, hx2⟩ := evalL_range n x
    obtain ⟨hy1, hy2⟩ := evalL_range n y
    obtain ⟨hz1, hz2⟩ := evalL_range n z
    exact dyadic_left_distrib n hx1 hx2 hy1 hy2 hz1 hz2
  | left b _ ih => simp [evalL, ih]
  | right a _ ih => simp [evalL, ih]

theorem evalL_eq_of_ldEq (n : ℕ) {a b : LTerm} (h : LDEq a b) :
    evalL n a = evalL n b := by
  induction h with
  | rel _ _ s => exact evalL_eq_of_ldStep n s
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Dougherty–Jech Lemma 2.7 (Dehornoy)**: every term `a` of depth `≤ k` satisfies
`a · u_k ≡_LD u_{k+1}` in the free monogenic left-distributive algebra. -/
theorem dot_uL_ldEq : ∀ (a : LTerm) (k : ℕ), depth a ≤ k → LDEq (.dot a (uL k)) (uL (k + 1))
  | .gen, k, _ => .refl _
  | .dot b c, 0, h => by simp [depth] at h
  | .dot b c, m + 1, h => by
    have hb : depth b ≤ m := by simp [depth] at h; omega
    have hc : depth c ≤ m := by simp [depth] at h; omega
    have ih_b : LDEq (.dot b (uL m)) (uL (m + 1)) := dot_uL_ldEq b m hb
    have ih_c : LDEq (.dot c (uL m)) (uL (m + 1)) := dot_uL_ldEq c m hc
    have ih_b' : LDEq (.dot b (uL (m + 1))) (uL (m + 2)) :=
      dot_uL_ldEq b (m + 1) (hb.trans (Nat.le_succ m))
    exact .trans _ _ _
      (ldEq_dot_right _ (.symm _ _ ih_b))
      (.trans _ _ _
        (.symm _ _ (.rel _ _ (.dist b c (uL m))))
        (.trans _ _ _ (ldEq_dot_right b ih_c) ih_b'))

/-! ## §2 Dehornoy's `∂`-operator, confluence, and `<_L`-trichotomy (Prop. 2.8, Lemma 2.9, Thm. 2.3) -/

/-- Dehornoy's right-distribution operator `a ⊗ b`. -/
def otimes (a : LTerm) : LTerm → LTerm
  | .gen => .dot a .gen
  | .dot b c => .dot (otimes a b) (otimes a c)

/-- Dehornoy's maximal parallel LD-step operator `∂ a`. -/
def partialD : LTerm → LTerm
  | .gen => .gen
  | .dot a b => otimes (partialD a) (partialD b)

theorem dot_reach_otimes (a : LTerm) : ∀ b : LTerm, LDReach (.dot a b) (otimes a b)
  | .gen => .refl
  | .dot b c =>
    (Relation.ReflTransGen.single (.dist a b c)).trans
      (ldReach_dot (dot_reach_otimes a b) (dot_reach_otimes a c))

theorem otimes_distrib (a b : LTerm) :
    ∀ c : LTerm, LDReach (otimes a (otimes b c)) (otimes (otimes a b) (otimes a c))
  | .gen => by
    simpa [otimes] using dot_reach_otimes (otimes a b) (otimes a .gen)
  | .dot c₁ c₂ =>
    ldReach_dot (otimes_distrib a b c₁) (otimes_distrib a b c₂)

theorem otimes_mono_left {a a' : LTerm} (h : LDReach a a') :
    ∀ b : LTerm, LDReach (otimes a b) (otimes a' b)
  | .gen => ldReach_dot_left .gen h
  | .dot b c => ldReach_dot (otimes_mono_left h b) (otimes_mono_left h c)

theorem otimes_step_right (a : LTerm) {b b' : LTerm} (h : LDStep b b') :
    LDStep (otimes a b) (otimes a b') := by
  induction h with
  | dist x y z => exact .dist (otimes a x) (otimes a y) (otimes a z)
  | left c _ ih => exact .left (otimes a c) ih
  | right x _ ih => exact .right (otimes a x) ih

theorem otimes_mono_right (a : LTerm) {b b' : LTerm} (h : LDReach b b') :
    LDReach (otimes a b) (otimes a b') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (otimes_step_right a step)

theorem reach_partialD : ∀ a : LTerm, LDReach a (partialD a)
  | .gen => .refl
  | .dot a b =>
    (ldReach_dot (reach_partialD a) (reach_partialD b)).trans
      (dot_reach_otimes (partialD a) (partialD b))

theorem dist_reach_otimes (a₁ a₂ a₃ : LTerm) :
    LDReach (.dot (.dot a₁ a₂) (.dot a₁ a₃)) (otimes a₁ (.dot a₂ a₃)) :=
  ldReach_dot (dot_reach_otimes a₁ a₂) (dot_reach_otimes a₁ a₃)

theorem step_reach_partialD {a b : LTerm} (h : LDStep a b) : LDReach b (partialD a) := by
  induction h with
  | dist a₁ a₂ a₃ =>
    exact (ldReach_dot
        (ldReach_dot (reach_partialD a₁) (reach_partialD a₂))
        (ldReach_dot (reach_partialD a₁) (reach_partialD a₃))).trans
      ((dist_reach_otimes (partialD a₁) (partialD a₂) (partialD a₃)).trans
        (otimes_mono_right (partialD a₁) (dot_reach_otimes (partialD a₂) (partialD a₃))))
  | left b _ ih =>
    exact (ldReach_dot ih (reach_partialD b)).trans (dot_reach_otimes (partialD _) (partialD b))
  | right a _ ih =>
    exact (ldReach_dot (reach_partialD a) ih).trans (dot_reach_otimes (partialD a) (partialD _))

theorem partialD_mono_step {a b : LTerm} (h : LDStep a b) :
    LDReach (partialD a) (partialD b) := by
  induction h with
  | dist a₁ a₂ a₃ => exact otimes_distrib (partialD a₁) (partialD a₂) (partialD a₃)
  | left b _ ih => exact otimes_mono_left ih (partialD b)
  | right a _ ih => exact otimes_mono_right (partialD a) ih

theorem partialD_mono {a b : LTerm} (h : LDReach a b) :
    LDReach (partialD a) (partialD b) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (partialD_mono_step step)

theorem partialD_iter_mono : ∀ (m : ℕ) {a b : LTerm}, LDReach a b →
    LDReach (partialD^[m] a) (partialD^[m] b)
  | 0, _, _, h => h
  | m + 1, _, _, h => by
    simp only [Function.iterate_succ_apply']
    exact partialD_mono (partialD_iter_mono m h)

theorem reach_partialD_iter (a : LTerm) : ∀ m : ℕ, LDReach a (partialD^[m] a)
  | 0 => .refl
  | m + 1 => by
    simp only [Function.iterate_succ_apply']
    exact (reach_partialD_iter a m).trans (reach_partialD _)

theorem partialD_iter_le (a : LTerm) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    LDReach (partialD^[m₁] a) (partialD^[m₂] a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact reach_partialD_iter (partialD^[m₁] a) d

/-- **Confluence of `→_LD` via `∂`**: every `LDEq a b` yields `m₁, m₂` with
`a →* ∂^{m₁} b` and `b →* ∂^{m₂} a`. -/
theorem ldEq_reach_iter_partialD_both {a b : LTerm} (h : LDEq a b) :
    (∃ m : ℕ, LDReach a (partialD^[m] b)) ∧ (∃ m : ℕ, LDReach b (partialD^[m] a)) := by
  induction h with
  | rel x y s =>
    exact ⟨⟨1, (Relation.ReflTransGen.single s).trans (reach_partialD y)⟩,
      ⟨1, step_reach_partialD s⟩⟩
  | refl x => exact ⟨⟨0, .refl⟩, ⟨0, .refl⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨⟨m₁, h₁⟩, ⟨k₁, g₁⟩⟩ := ih1
    obtain ⟨⟨m₂, h₂⟩, ⟨k₂, g₂⟩⟩ := ih2
    refine ⟨⟨m₁ + m₂, h₁.trans (by
      simpa only [Function.iterate_add_apply] using partialD_iter_mono m₁ h₂)⟩,
      ⟨k₂ + k₁, g₂.trans (by
      simpa only [Function.iterate_add_apply] using partialD_iter_mono k₂ g₁)⟩⟩

theorem ldEq_reach_iter_partialD {a b : LTerm} (h : LDEq a b) :
    ∃ m : ℕ, LDReach a (partialD^[m] b) :=
  (ldEq_reach_iter_partialD_both h).1

/-! ## §3 Left subterms, Lemma 2.9, and Dehornoy's Theorem 2.3 (trichotomy of `<_L`) -/

/-- `LeftSub a b` means `a` is a proper syntactic left-spine subterm of `b`
(i.e. `b = ((a · c₁) · … ) · cᵣ` with `r ≥ 1`, without applying LD). -/
inductive LeftSub : LTerm → LTerm → Prop
  | base (a c : LTerm) : LeftSub a (.dot a c)
  | step {a b : LTerm} (c : LTerm) : LeftSub a b → LeftSub a (.dot b c)

theorem leftSub_trichotomy_of_common {a b w : LTerm}
    (ha : LeftSub a w) (hb : LeftSub b w) :
    a = b ∨ LeftSub a b ∨ LeftSub b a := by
  induction ha generalizing b with
  | base c =>
    cases hb with
    | base => exact Or.inl rfl
    | step _ h => exact Or.inr (Or.inr h)
  | step c ha' ih =>
    cases hb with
    | base => exact Or.inr (Or.inl ha')
    | step _ hb' => exact ih hb'

/-- **Dougherty–Jech Lemma 2.9 (one step)**: if `a` is a left subterm of `b` and
`b →_LD b'`, then some `a'` with `a →* a'` is a left subterm of `b'`. -/
theorem leftSub_step {a b b' : LTerm} (hsub : LeftSub a b) (hstep : LDStep b b') :
    ∃ a', LeftSub a' b' ∧ LDReach a a' := by
  induction hsub generalizing b' with
  | base c =>
    cases hstep with
    | dist _ x y => exact ⟨a, .step (.dot a y) (.base a x), .refl⟩
    | left _ hs => exact ⟨_, .base _ c, .single hs⟩
    | right _ _ => exact ⟨a, .base a _, .refl⟩
  | step c hsub' ih =>
    cases hstep with
    | dist _ x y => exact ⟨a, .step _ (.step x hsub'), .refl⟩
    | left _ hs =>
      obtain ⟨a', ha', hr⟩ := ih hs
      exact ⟨a', .step c ha', hr⟩
    | right _ _ => exact ⟨a, .step _ hsub', .refl⟩

/-- **Dougherty–Jech Lemma 2.9**: left-subterm preservation under `→*`. -/
theorem leftSub_reach {a b b' : LTerm} (hsub : LeftSub a b) (hreach : LDReach b b') :
    ∃ a', LeftSub a' b' ∧ LDReach a a' := by
  induction hreach with
  | refl => exact ⟨a, hsub, .refl⟩
  | tail _ step ih =>
    obtain ⟨a₁, hsub₁, hr₁⟩ := ih
    obtain ⟨a₂, hsub₂, hr₂⟩ := leftSub_step hsub₁ step
    exact ⟨a₂, hsub₂, hr₁.trans hr₂⟩

/-- The left-divisibility relation `<_L` in the free monogenic LD algebra `F₁`. -/
def LDLt (a b : LTerm) : Prop :=
  ∃ a' b', LDEq a a' ∧ LDEq b b' ∧ LeftSub a' b'

/-- **Dehornoy's Theorem 2.3 (Dougherty–Jech Thm. 2.3)**: `<_L` is trichotomous on
the free monogenic left-distributive algebra. -/
theorem ld_trichotomy (a b : LTerm) : LDEq a b ∨ LDLt a b ∨ LDLt b a := by
  let k := max (depth a) (depth b)
  have ha : LDEq (.dot a (uL k)) (uL (k + 1)) := dot_uL_ldEq a k (le_max_left _ _)
  have hb : LDEq (.dot b (uL k)) (uL (k + 1)) := dot_uL_ldEq b k (le_max_right _ _)
  obtain ⟨m₁, hm₁⟩ := ldEq_reach_iter_partialD ha
  obtain ⟨m₂, hm₂⟩ := ldEq_reach_iter_partialD hb
  let m := max m₁ m₂
  let w := partialD^[m] (uL (k + 1))
  have ha_w : LDReach (.dot a (uL k)) w := hm₁.trans (partialD_iter_le _ (le_max_left _ _))
  have hb_w : LDReach (.dot b (uL k)) w := hm₂.trans (partialD_iter_le _ (le_max_right _ _))
  obtain ⟨a', ha'w, ha'r⟩ := leftSub_reach (.base a (uL k)) ha_w
  obtain ⟨b', hb'w, hb'r⟩ := leftSub_reach (.base b (uL k)) hb_w
  rcases leftSub_trichotomy_of_common ha'w hb'w with rfl | hlt | hgt
  · exact Or.inl (.trans _ _ _ (ldEq_of_reach ha'r) (.symm _ _ (ldEq_of_reach hb'r)))
  · exact Or.inr (Or.inl ⟨a', b', ldEq_of_reach ha'r, ldEq_of_reach hb'r, hlt⟩)
  · exact Or.inr (Or.inr ⟨b', a', ldEq_of_reach hb'r, ldEq_of_reach ha'r, hgt⟩)

/-- Left multiplication preserves `<_L` in `F₁`. -/
theorem leftSub_dot_left_ldEq (c : LTerm) {a b : LTerm} (h : LeftSub a b) :
    ∃ w, LDEq (.dot c b) w ∧ LeftSub (.dot c a) w := by
  induction h with
  | base d =>
    exact ⟨.dot (.dot c a) (.dot c d), .rel _ _ (.dist c a d), .base (.dot c a) (.dot c d)⟩
  | step d _ ih =>
    obtain ⟨w₁, hw₁, hsub₁⟩ := ih
    exact ⟨.dot w₁ (.dot c d),
      .trans _ _ _ (.rel _ _ (.dist c _ d)) (ldEq_dot_left (.dot c d) hw₁),
      .step (.dot c d) hsub₁⟩

theorem ldLt_dot_left (c : LTerm) {a b : LTerm} (h : LDLt a b) :
    LDLt (.dot c a) (.dot c b) := by
  obtain ⟨a', b', ha, hb, hsub⟩ := h
  obtain ⟨w, hw, hsub'⟩ := leftSub_dot_left_ldEq c hsub
  exact ⟨.dot c a', w, ldEq_dot_right c ha, .trans _ _ _ (ldEq_dot_right c hb) hw, hsub'⟩

/-! ## §4 Positive-integer words, persistence, and Signature Lemma 4.3 -/

/-- Left-associated embedding of positive integers `k + 1` into `LTerm`:
`numL 0 = 1`, `numL (k + 1) = (numL k) · 1`. -/
def numL : ℕ → LTerm
  | 0 => .gen
  | k + 1 => .dot (numL k) .gen

theorem evalL_numL (n : ℕ) : ∀ k : ℕ, evalL n (numL k) = PositiveResidue (2 ^ n) (k + 1)
  | 0 => (positiveResidue_identity Nat.one_pos Nat.one_le_two_pow).symm
  | k + 1 => by
    have ih := evalL_numL n k
    show value (2 ^ n) (evalL n (numL k)) 1 = PositiveResidue (2 ^ n) (k + 2)
    rw [ih]
    have hp : 0 < PositiveResidue (2 ^ n) (k + 1) := positiveResidue_pos _ _
    have hle : PositiveResidue (2 ^ n) (k + 1) ≤ 2 ^ n :=
      positiveResidue_le (Nat.two_pow_pos n) _
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [(value_source (2 ^ n)).first hp hlt]
      simp only [PositiveResidue, Nat.add_sub_cancel] at hlt ⊢
      change k % 2 ^ n + 1 + 1 = (k + 1) % 2 ^ n + 1
      have hmod : (k + 1) % 2 ^ n = k % 2 ^ n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ n)]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · rw [heq, (value_source (2 ^ n)).top Nat.one_pos Nat.one_le_two_pow]
      simp only [PositiveResidue, Nat.add_sub_cancel] at heq ⊢
      change 1 = (k + 1) % 2 ^ n + 1
      have hdiv : 2 ^ n ∣ k + 1 := by
        have := Nat.div_add_mod k (2 ^ n)
        refine ⟨k / 2 ^ n + 1, ?_⟩
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hmod : (k + 1) % 2 ^ n = 0 := Nat.mod_eq_zero_of_dvd hdiv
      omega

theorem evalL_numL_of_le {n k : ℕ} (h : k + 1 ≤ 2 ^ n) : evalL n (numL k) = k + 1 := by
  rw [evalL_numL, positiveResidue_identity (Nat.succ_pos k) h]

/-- Iterated dyadic projection `PositiveResidue (2^m) (evalL n t) = evalL m t` for `m ≤ n`. -/
theorem evalL_proj_le {m n : ℕ} (hmn : m ≤ n) (t : LTerm) :
    PositiveResidue (2 ^ m) (evalL n t) = evalL m t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    obtain ⟨h1, h2⟩ := evalL_range m t
    exact positiveResidue_identity h1 h2
  | succ d ih =>
    have hstep := evalL_proj (m + d) t
    have hpos : 0 < evalL (m + d + 1) t := (evalL_range (m + d + 1) t).1
    have hpow : 2 ^ m ∣ 2 ^ (m + d) := pow_dvd_pow 2 (Nat.le_add_right m d)
    have hmod : PositiveResidue (2 ^ m) (PositiveResidue (2 ^ (m + d)) (evalL (m + d + 1) t)) =
        PositiveResidue (2 ^ m) (evalL (m + d + 1) t) := by
      simp only [PositiveResidue, Nat.add_sub_cancel]
      exact congrArg (· + 1) (Nat.mod_mod_of_dvd _ hpow)
    show PositiveResidue (2 ^ m) (evalL (m + d + 1) t) = evalL m t
    rw [← hmod, hstep, ih (Nat.le_add_right m d)]

/-- Downward persistence of `evalL n t = 2 ^ n` (contrapositive of upward persistence). -/
theorem evalL_top_of_le {m n : ℕ} (hmn : m ≤ n) {t : LTerm} (ht : evalL n t = 2 ^ n) :
    evalL m t = 2 ^ m := by
  rw [← evalL_proj_le hmn t, ht]
  exact (positiveResidue_top_iff (Nat.two_pow_pos m) (Nat.two_pow_pos n)).2 (pow_dvd_pow 2 hmn)

theorem evalL_ne_top_of_le {m n : ℕ} (hmn : m ≤ n) {t : LTerm} (ht : evalL m t ≠ 2 ^ m) :
    evalL n t ≠ 2 ^ n :=
  fun h => ht (evalL_top_of_le hmn h)

theorem evalL_zero_eq_one (t : LTerm) : evalL 0 t = 1 := by
  obtain ⟨h1, h2⟩ := evalL_range 0 t
  omega

/-- Signature existence (Dougherty–Jech Def. 4.2): if `b` is nonzero at some level,
there is a largest `s` with `evalL s b = 2 ^ s`. -/
theorem exists_signature {b : LTerm} (hb : ∃ n, evalL n b ≠ 2 ^ n) :
    ∃ s : ℕ, evalL s b = 2 ^ s ∧ ∀ n > s, evalL n b ≠ 2 ^ n := by
  classical
  let k := Nat.find hb
  have hk : evalL k b ≠ 2 ^ k := Nat.find_spec hb
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    exact hk (evalL_zero_eq_one b)
  refine ⟨k - 1, ?_, ?_⟩
  · by_contra hne
    exact Nat.find_min hb (show k - 1 < k by omega) hne
  · intro n hn
    exact evalL_ne_top_of_le (by omega : k ≤ n) hk

/-- **Dougherty–Jech Lemma 4.3**: if `s` is the signature of `b`, then for every `a` and `n`,
`evalL n (a · b) = 2 ^ n ↔ evalL n (a · 2^s) = 2 ^ n`. -/
theorem signature_mul_top_iff {b : LTerm} {s : ℕ}
    (hs_eq : evalL s b = 2 ^ s) (hs_gt : ∀ n > s, evalL n b ≠ 2 ^ n)
    (a : LTerm) (n : ℕ) :
    evalL n (.dot a b) = 2 ^ n ↔ evalL n (.dot a (numL (2 ^ s - 1))) = 2 ^ n := by
  obtain ⟨ha1, ha2⟩ := evalL_range n a
  obtain ⟨hb1, hb2⟩ := evalL_range n b
  obtain ⟨q, hq⟩ := firstHit_any_row ha1 ha2
  have hqdvd : q ∣ 2 ^ n := (topColumn_iff_periods_dvd (2 ^ n)).1 (dyadic_top n) _ _ ha1 ha2 hq
  obtain ⟨r, hrn, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hqdvd
  have hnum_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hsub : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel hnum_pos
  have hL : evalL n (.dot a b) = 2 ^ n ↔ 2 ^ r ∣ evalL n b :=
    hit_iff_dvd ha1 ha2 hq hb1 hb2
  have hR : evalL n (.dot a (numL (2 ^ s - 1))) = 2 ^ n ↔ 2 ^ r ∣ 2 ^ s := by
    obtain ⟨hc1, hc2⟩ := evalL_range n (numL (2 ^ s - 1))
    change value (2 ^ n) (evalL n a) (evalL n (numL (2 ^ s - 1))) = 2 ^ n ↔ 2 ^ r ∣ 2 ^ s
    rw [hit_iff_dvd ha1 ha2 hq hc1 hc2, evalL_numL, hsub,
      residue_dvd_iff (Nat.two_pow_pos n) hnum_pos (pow_dvd_pow 2 hrn)]
  rw [hL, hR]
  by_cases hns : n ≤ s
  · have hbt : evalL n b = 2 ^ n := evalL_top_of_le hns hs_eq
    rw [hbt]
    exact ⟨fun _ => pow_dvd_pow 2 (hrn.trans hns), fun _ => pow_dvd_pow 2 hrn⟩
  · have hsn : s < n := by omega
    have hdiv_s : 2 ^ s ∣ evalL n b := by
      rw [← positiveResidue_top_iff (Nat.two_pow_pos s) hb1, evalL_proj_le hsn.le b, hs_eq]
    have hndiv_s1 : ¬ 2 ^ (s + 1) ∣ evalL n b := by
      rw [← positiveResidue_top_iff (Nat.two_pow_pos (s + 1)) hb1,
        evalL_proj_le hsn b]
      exact hs_gt (s + 1) (Nat.lt_succ_self s)
    constructor
    · intro hdvd
      by_contra hnr
      have hrs : s + 1 ≤ r := by
        have hle : ¬ r ≤ s := fun h => hnr (pow_dvd_pow 2 h)
        omega
      exact hndiv_s1 ((pow_dvd_pow 2 hrs).trans hdvd)
    · intro hdvd
      exact hdvd.trans hdiv_s

/-! ## §5 Dougherty–Jech Theorem 4.4 and the converse of `laver_F_total_of_wf` -/

/-- Equivalence in the inverse-limit algebra `A_∞`: equal in every finite Laver table `A_n`. -/
def InfEq (a b : LTerm) : Prop := ∀ n : ℕ, evalL n a = evalL n b

/-- The left-divisibility order `<_L` in `A_∞`. -/
def InfLt (a b : LTerm) : Prop :=
  ∃ a' b', InfEq a a' ∧ InfEq b b' ∧ LeftSub a' b'

theorem infEq_of_ldEq {a b : LTerm} (h : LDEq a b) : InfEq a b :=
  fun n => evalL_eq_of_ldEq n h

theorem infLt_of_ldLt {a b : LTerm} (h : LDLt a b) : InfLt a b := by
  obtain ⟨a', b', ha, hb, hsub⟩ := h
  exact ⟨a', b', infEq_of_ldEq ha, infEq_of_ldEq hb, hsub⟩

/-- DJ 4.4 (i): `(A_∞, ·)` is the free monogenic left-distributive algebra. -/
def AInfFree : Prop := ∀ a b : LTerm, InfEq a b → LDEq a b

/-- DJ 4.4 (iii): `A_∞` satisfies the left cancellation law. -/
def AInfLeftCancel : Prop := ∀ c a b : LTerm, InfEq (.dot c a) (.dot c b) → InfEq a b

/-- DJ 4.4 (iv): `<_L` on `A_∞` is irreflexive. -/
def AInfLtIrrefl : Prop := ∀ a : LTerm, ¬ InfLt a a

/-- DJ 4.4 (v): if `a <_L b` in `A_∞`, then `evalL n a < evalL n b` for all large `n`. -/
def AInfLtEventuallyLt : Prop :=
  ∀ a b : LTerm, InfLt a b → ∃ N : ℕ, ∀ n ≥ N, evalL n a < evalL n b

/-- DJ 4.4 (vi): every one-generator term is nonzero in some `A_n`. -/
def AllTermsNonzero : Prop := ∀ a : LTerm, ∃ n : ℕ, evalL n a ≠ 2 ^ n

/-- DJ 4.4 (vii): Laver's `F` is total (`∀ k, ∃ n, [u_k]_n ≠ 2^n`). -/
def FTotal : Prop := ∀ k : ℕ, ∃ n : ℕ, evalL n (uL k) ≠ 2 ^ n

/-- DJ 4.4 (viii): for every `k ≥ 1`, `[1 · k]_n ≠ 2^n` for some `n`. -/
def RowOneNonzero : Prop := ∀ k : ℕ, ∃ n : ℕ, evalL n (.dot .gen (numL k)) ≠ 2 ^ n

/-- Equivalent period formulation: the period of row `1` in `A_n` is unbounded. -/
def RowOnePeriodUnbounded : Prop :=
  ∀ B : ℕ, ∃ n p : ℕ, FirstHit (2 ^ n) 1 p ∧ B < p

/-- **Explicit-depth `(vii) → (vi)`**: for every term `a` and every `n`,
`[u_{depth a}]_n ≠ 2^n → [a]_n ≠ 2^n` (syntactic Lemma 2.7 route). -/
theorem evalL_ne_top_of_uL (a : LTerm) (n : ℕ)
    (hu : evalL n (uL (depth a)) ≠ 2 ^ n) : evalL n a ≠ 2 ^ n := by
  intro ha
  let u := uL (depth a)
  have h1 : evalL n (.dot a u) = evalL n (uL (depth a + 1)) :=
    evalL_eq_of_ldEq n (dot_uL_ldEq a (depth a) le_rfl)
  have h2 : evalL n (.dot u u) = evalL n (uL (depth a + 1)) :=
    evalL_eq_of_ldEq n (dot_uL_ldEq u (depth a) (depth_uL (depth a)).le)
  obtain ⟨hu1, hu2⟩ := evalL_range n u
  have h3 : evalL n (.dot a u) = evalL n u := by
    change value (2 ^ n) (evalL n a) (evalL n u) = evalL n u
    rw [ha, (value_source (2 ^ n)).top hu1 hu2]
  have h4 : value (2 ^ n) (evalL n u) (evalL n u) = evalL n u := by
    change evalL n (.dot u u) = evalL n u
    rw [h2, ← h1, h3]
  have hlt : evalL n u < 2 ^ n := lt_of_le_of_ne hu2 hu
  have hgt : evalL n u < value (2 ^ n) (evalL n u) (evalL n u) :=
    (value_range hu1 hu2 hu1 hu2).2.2 hlt
  omega

/-- **Converse of `LaverFBridge.laver_F_total_of_wf`**: totality of Laver's `F` implies
well-foundedness of Qi's term-labelled semantic order `laverLevels.Prec`. -/
theorem laver_wf_of_F_total (hF : FTotal) : WellFounded laverLevels.Prec :=
  laver_wf_iff.2 fun a =>
    let ⟨n, hn⟩ := hF (depth a)
    ⟨n, evalL_ne_top_of_uL a n hn⟩

/-- **Exact equivalence for `LaverFBridge`**: `WellFounded laverLevels.Prec ↔ F total`. -/
theorem laver_wf_iff_F_total : WellFounded laverLevels.Prec ↔ FTotal :=
  ⟨laver_F_total_of_wf, laver_wf_of_F_total⟩

theorem dj_i_to_viii (h : AInfFree) : RowOneNonzero := by
  intro k
  by_contra hall
  push Not at hall
  have heq : InfEq (.dot .gen (numL (k + 1))) (.dot .gen .gen) := by
    intro n
    have hdist : evalL n (.dot .gen (.dot (numL k) .gen)) =
        evalL n (.dot (.dot .gen (numL k)) (.dot .gen .gen)) :=
      evalL_eq_of_ldStep n (.dist .gen (numL k) .gen)
    obtain ⟨h1, h2⟩ := evalL_range n (.dot .gen .gen)
    change evalL n (.dot .gen (.dot (numL k) .gen)) = evalL n (.dot .gen .gen)
    rw [hdist]
    change value (2 ^ n) (evalL n (.dot .gen (numL k))) (evalL n (.dot .gen .gen)) = _
    rw [hall n, (value_source (2 ^ n)).top h1 h2]
  have hld : LDEq (.dot .gen .gen) (.dot .gen (numL (k + 1))) := .symm _ _ (h _ _ heq)
  have hsyn := ldEq_gen_dot_gen_iff.1 hld
  cases hsyn

theorem dj_iii_to_viii (h : AInfLeftCancel) : RowOneNonzero := by
  intro k
  by_contra hall
  push Not at hall
  have heq : InfEq (.dot .gen (numL (k + 1))) (.dot .gen .gen) := by
    intro n
    have hdist : evalL n (.dot .gen (.dot (numL k) .gen)) =
        evalL n (.dot (.dot .gen (numL k)) (.dot .gen .gen)) :=
      evalL_eq_of_ldStep n (.dist .gen (numL k) .gen)
    obtain ⟨h1, h2⟩ := evalL_range n (.dot .gen .gen)
    change evalL n (.dot .gen (.dot (numL k) .gen)) = evalL n (.dot .gen .gen)
    rw [hdist]
    change value (2 ^ n) (evalL n (.dot .gen (numL k))) (evalL n (.dot .gen .gen)) = _
    rw [hall n, (value_source (2 ^ n)).top h1 h2]
  have hcancel : InfEq (numL (k + 1)) .gen := h .gen _ _ heq
  have hle : k + 2 ≤ 2 ^ (k + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hv := hcancel (k + 2)
  rw [evalL_numL_of_le hle] at hv
  change k + 2 = 1 at hv
  omega

theorem dj_viii_to_vii (h : RowOneNonzero) : FTotal := by
  intro k
  induction k with
  | zero => exact ⟨1, by decide⟩
  | succ k ih =>
    obtain ⟨s, hs_eq, hs_gt⟩ := exists_signature ih
    obtain ⟨n, hn⟩ := h (2 ^ s - 1)
    refine ⟨n, ?_⟩
    intro htop
    exact hn ((signature_mul_top_iff hs_eq hs_gt .gen n).1 htop)

theorem dj_vii_to_vi (h : FTotal) : AllTermsNonzero := fun a =>
  let ⟨n, hn⟩ := h (depth a)
  ⟨n, evalL_ne_top_of_uL a n hn⟩

theorem leftSub_eventually_lt (h : AllTermsNonzero) {a b : LTerm} (hsub : LeftSub a b) :
    ∃ N : ℕ, ∀ n ≥ N, evalL n a < evalL n b := by
  induction hsub with
  | base c =>
    obtain ⟨N₁, hN₁⟩ := h a
    obtain ⟨N₂, hN₂⟩ := h (.dot a c)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have ha_ne : evalL n a ≠ 2 ^ n := evalL_ne_top_of_le (le_trans (le_max_left _ _) hn) hN₁
    obtain ⟨ha1, ha2⟩ := evalL_range n a
    obtain ⟨hc1, hc2⟩ := evalL_range n c
    exact (value_range ha1 ha2 hc1 hc2).2.2 (lt_of_le_of_ne ha2 ha_ne)
  | step c _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := h _
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hlt1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hb_ne : evalL n _ ≠ 2 ^ n := evalL_ne_top_of_le (le_trans (le_max_right _ _) hn) hN₂
    obtain ⟨hb1, hb2⟩ := evalL_range n _
    obtain ⟨hc1, hc2⟩ := evalL_range n c
    have hlt2 := (value_range hb1 hb2 hc1 hc2).2.2 (lt_of_le_of_ne hb2 hb_ne)
    exact lt_trans hlt1 hlt2

theorem dj_vi_to_v (h : AllTermsNonzero) : AInfLtEventuallyLt := by
  intro a b ⟨a', b', ha, hb, hsub⟩
  obtain ⟨N, hN⟩ := leftSub_eventually_lt h hsub
  exact ⟨N, fun n hn => by rw [ha n, hb n]; exact hN n hn⟩

theorem dj_v_to_iv (h : AInfLtEventuallyLt) : AInfLtIrrefl := by
  intro a haa
  obtain ⟨N, hN⟩ := h a a haa
  exact lt_irrefl _ (hN N le_rfl)

theorem dj_iv_to_i (h : AInfLtIrrefl) : AInfFree := by
  intro a b hab
  rcases ld_trichotomy a b with heq | hlt | hgt
  · exact heq
  · obtain ⟨a', b', ha', hb', hsub⟩ := infLt_of_ldLt hlt
    exact (h a ⟨a', b', ha', fun n => (hab n).trans (hb' n), hsub⟩).elim
  · obtain ⟨b', a', hb', ha', hsub⟩ := infLt_of_ldLt hgt
    exact (h a ⟨b', a', fun n => (hab n).trans (hb' n), ha', hsub⟩).elim

theorem dj_iv_to_iii (h : AInfLtIrrefl) : AInfLeftCancel := by
  intro c a b hcab
  rcases ld_trichotomy a b with heq | hlt | hgt
  · exact infEq_of_ldEq heq
  · obtain ⟨x', y', hx', hy', hsub⟩ := infLt_of_ldLt (ldLt_dot_left c hlt)
    exact (h (.dot c a) ⟨x', y', hx', fun n => (hcab n).trans (hy' n), hsub⟩).elim
  · obtain ⟨y', x', hy', hx', hsub⟩ := infLt_of_ldLt (ldLt_dot_left c hgt)
    exact (h (.dot c a) ⟨y', x', fun n => (hcab n).trans (hy' n), hx', hsub⟩).elim

theorem dj_viii_iff_period_unbounded : RowOneNonzero ↔ RowOnePeriodUnbounded := by
  constructor
  · intro h B
    obtain ⟨n, hn⟩ := h (2 ^ B - 1)
    obtain ⟨p, hp⟩ := firstHit_any_row Nat.one_pos Nat.one_le_two_pow
    have hpdvd : p ∣ 2 ^ n :=
      (topColumn_iff_periods_dvd (2 ^ n)).1 (dyadic_top n) _ _ Nat.one_pos Nat.one_le_two_pow hp
    obtain ⟨r, hrn, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hpdvd
    have hsub : 2 ^ B - 1 + 1 = 2 ^ B := Nat.sub_add_cancel (Nat.two_pow_pos B)
    have hndvd : ¬ 2 ^ r ∣ 2 ^ B := by
      intro hdvd
      apply hn
      obtain ⟨hc1, hc2⟩ := evalL_range n (numL (2 ^ B - 1))
      change value (2 ^ n) 1 (evalL n (numL (2 ^ B - 1))) = 2 ^ n
      rw [hit_iff_dvd Nat.one_pos Nat.one_le_two_pow hp hc1 hc2, evalL_numL, hsub,
        residue_dvd_iff (Nat.two_pow_pos n) (Nat.two_pow_pos B) (pow_dvd_pow 2 hrn)]
      exact hdvd
    have hBr : B < r := by
      by_contra hle
      exact hndvd (pow_dvd_pow 2 (by omega))
    refine ⟨n, 2 ^ r, hp, ?_⟩
    exact lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by decide) hBr)
  · intro h k
    obtain ⟨n, p, hp, hkp⟩ := h (k + 1)
    have hle : k + 1 ≤ 2 ^ n := le_trans hkp.le hp.2.1
    refine ⟨n, ?_⟩
    intro htop
    obtain ⟨hc1, hc2⟩ := evalL_range n (numL k)
    have hdvd : p ∣ evalL n (numL k) :=
      (hit_iff_dvd Nat.one_pos Nat.one_le_two_pow hp hc1 hc2).1 htop
    rw [evalL_numL_of_le hle] at hdvd
    have hple : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
    omega

/-- **Dougherty–Jech Theorem 4.4 (monogenic 9-way TFAE)**:
all seven monogenic clauses `(i), (iii)–(viii)`, well-foundedness of `laverLevels.Prec`,
and unboundedness of the row-1 period in `A_n` are pairwise equivalent unconditionally. -/
theorem dougherty_jech_4_4_tfae :
    List.TFAE
      [ AInfFree
      , AInfLeftCancel
      , AInfLtIrrefl
      , AInfLtEventuallyLt
      , AllTermsNonzero
      , FTotal
      , RowOneNonzero
      , RowOnePeriodUnbounded
      , WellFounded laverLevels.Prec ] := by
  tfae_have 1 → 7 := dj_i_to_viii
  tfae_have 2 → 7 := dj_iii_to_viii
  tfae_have 7 → 6 := dj_viii_to_vii
  tfae_have 6 → 5 := dj_vii_to_vi
  tfae_have 5 → 4 := dj_vi_to_v
  tfae_have 4 → 3 := dj_v_to_iv
  tfae_have 3 → 1 := dj_iv_to_i
  tfae_have 3 → 2 := dj_iv_to_iii
  tfae_have 7 ↔ 8 := dj_viii_iff_period_unbounded
  tfae_have 9 ↔ 6 := laver_wf_iff_F_total
  tfae_finish

/-- Corollary: `A_∞` free (or equivalently unbounded row-1 period, left cancellation,
irreflexive `<_L`, or `WellFounded laverLevels.Prec`) implies totality of Qi's numeric `f`. -/
theorem qi_total_of_AInfFree (h : AInfFree) {P : LogicUnity.TrackA.Raw.Pat}
    (v : LogicUnity.CrossRepo.RawBLPWellFormed.Valid P) {m : ℕ} (hm : 0 < m) :
    ∃! u, LogicUnity.CrossRepo.QiEvaluator.Computes P m u :=
  AppDyadicCritical.total_of_F (dj_viii_to_vii (dj_i_to_viii h)) v hm

theorem qi_total_of_period_unbounded (h : RowOnePeriodUnbounded) {P : LogicUnity.TrackA.Raw.Pat}
    (v : LogicUnity.CrossRepo.RawBLPWellFormed.Valid P) {m : ℕ} (hm : 0 < m) :
    ∃! u, LogicUnity.CrossRepo.QiEvaluator.Computes P m u :=
  AppDyadicCritical.total_of_F (dj_viii_to_vii (dj_viii_iff_period_unbounded.2 h)) v hm

end LogicUnity.CrossRepo.LaverDoughertyJech

#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.dot_uL_ldEq
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.ldEq_reach_iter_partialD
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.leftSub_reach
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.ld_trichotomy
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.signature_mul_top_iff
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.evalL_ne_top_of_uL
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.laver_wf_of_F_total
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.laver_wf_iff_F_total
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.dougherty_jech_4_4_tfae
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.qi_total_of_AInfFree
#print axioms LogicUnity.CrossRepo.LaverDoughertyJech.qi_total_of_period_unbounded
