import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysPull

/-!
# x·ω^(ω^j) is definable from + alone

`mul_def`: for each j the relation x·ω^(ω^j) = y is defined from + and < by a first-order formula `IsMul j` with quantifiers over ordinals below y or z. So systems with these
products say nothing that first-order formulas over + cannot say, and the known decision procedures for the first-order theory of ordinals with + apply to them.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal
open LogicUnity.CrossRepo.MainMeasSum (sm sm_lt)

set_option autoImplicit false

universe u

/-- p is not 0, 1 and not a sum of two smaller ordinals: p = ω^f with f ≠ 0. -/
def Ind (p : Ordinal.{u}) : Prop := 1 < p ∧ ∀ a < p, ∀ b < p, a + b < p

/-- The powers ω^f for which f is a nonzero multiple of ω^j: at j + 1 those that are limits of such powers for j. -/
def Mult : ℕ → Ordinal.{u} → Prop
  | 0, p => Ind p
  | j+1, p => Ind p ∧ ∀ q < p, ∃ q', Mult j q' ∧ q < q' ∧ q' < p

/-- The definition of the product: the next such power after x. -/
def IsMul (j : ℕ) (x y : Ordinal.{u}) : Prop := (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ Mult j y ∧ x < y ∧ ∀ z, Mult j z → x < z → y ≤ z)

theorem ind_iff (p : Ordinal.{u}) : Ind p ↔ ∃ f : Ordinal.{u}, f ≠ 0 ∧ p = ω ^ f := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases isPrincipal_add_iff_zero_or_omega0_opow.mp (fun a b ha hb => h2 a ha b hb : IsPrincipal (· + ·) p) with rfl | ⟨f, rfl⟩
    · exact absurd h1 not_lt_zero
    · exact ⟨f, fun z => by rw [z] at h1; simp at h1, rfl⟩
  · rintro ⟨f, h, rfl⟩
    exact ⟨one_lt_opow.mpr ⟨one_lt_omega0, h⟩, fun a ha b hb => isPrincipal_add_omega0_opow f ha hb⟩

theorem opw_lt {a b : Ordinal.{u}} : (ω : Ordinal.{u}) ^ a < ω ^ b ↔ a < b := opow_lt_opow_iff_right one_lt_omega0

theorem mult_iff : ∀ (j : ℕ) (p : Ordinal.{u}), Mult j p ↔ ∃ q : Ordinal.{u}, q ≠ 0 ∧ p = ω ^ (ω ^ j * q : Ordinal.{u})
  | 0, p => by simp only [Mult, ind_iff, pow_zero, one_mul]
  | j+1, p => by
    have w := w_pos.{u} j
    have ml {a b : Ordinal.{u}} : ω ^ j * a < ω ^ j * b ↔ a < b := mul_lt_mul_iff_right₀ w
    simp only [Mult, ind_iff, mult_iff j]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, H⟩
      have key {b : Ordinal.{u}} (l : ω ^ j * b < f) : ∃ r, b < r ∧ ω ^ j * r < f := by
        obtain ⟨_, ⟨r, -, rfl⟩, l1, l2⟩ := H _ (opw_lt.mpr l)
        exact ⟨r, ml.mp (opw_lt.mp l1), opw_lt.mp l2⟩
      have e : f = ω ^ j * (f / ω ^ j) := by
        refine le_antisymm (not_lt.mp fun l => ?_) (Ordinal.mul_div_le _ _)
        obtain ⟨r, h1, h2⟩ := key l
        have := Ordinal.lt_mul_succ_div f w.ne'
        exact absurd (ml.mp (h2.trans this)) (not_lt.mpr (Order.succ_le_of_lt h1))
      generalize f / ω ^ j = b at e
      subst e
      have b0 : b ≠ 0 := fun z => hf (by rw [z, mul_zero])
      have lim : Order.IsSuccLimit b := by
        refine Ordinal.isSuccLimit_iff.mpr ⟨b0, Order.isSuccPrelimit_of_succ_lt fun c hc => ?_⟩
        obtain ⟨r, h1, h2⟩ := key (ml.mpr hc)
        exact (Order.succ_le_of_lt h1).trans_lt (ml.mp h2)
      obtain ⟨q, rfl⟩ := isSuccPrelimit_iff_omega0_dvd.mp lim.isSuccPrelimit
      exact ⟨q, fun z => b0 (by rw [z, mul_zero]), by rw [pow_succ, mul_assoc]⟩
    · rintro ⟨q, hq, rfl⟩
      have lim : Order.IsSuccLimit (ω * q) := Ordinal.isSuccLimit_iff.mpr ⟨mul_ne_zero omega0_ne_zero hq, isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)⟩
      refine ⟨⟨_, mul_ne_zero (w_pos (j+1)).ne' hq, rfl⟩, fun p hp => ?_⟩
      rw [pow_succ, mul_assoc] at hp ⊢
      obtain ⟨c, hc, l⟩ : ∃ c < ω * q, p < ω ^ (ω ^ j * c : Ordinal.{u}) := by
        by_cases z : p = 0
        · exact ⟨0, lim.bot_lt, by rw [z]; exact opow_pos _ omega0_pos⟩
        · obtain ⟨c, hc, l⟩ := (lt_mul_iff_of_isSuccLimit lim).mp ((lt_opow_iff_log_lt one_lt_omega0 z).mp hp)
          exact ⟨c, hc, (lt_opow_iff_log_lt one_lt_omega0 z).mpr l⟩
      have hs := lim.succ_lt hc
      exact ⟨_, ⟨Order.succ c, (not_lt_zero.elim ∘ fun e : Order.succ c = 0 => e ▸ Order.lt_succ c), rfl⟩, l.trans (opw_lt.mpr (ml.mpr (Order.lt_succ c))), opw_lt.mpr (ml.mpr hs)⟩

/-- **x·ω^(ω^j) = y is definable from + and <**, for each j. -/
theorem mul_def (j : ℕ) (x y : Ordinal.{u}) : x * ω ^ (ω ^ j : Ordinal.{u}) = y ↔ IsMul j x y := by
  have w := w_pos.{u} j
  have ml {a b : Ordinal.{u}} : ω ^ j * a < ω ^ j * b ↔ a < b := mul_lt_mul_iff_right₀ w
  by_cases z : x = 0
  · subst z
    rw [zero_mul, IsMul]
    simp [eq_comm]
  obtain ⟨L, d, e⟩ := exps x
  match L, d, e with
  | [], _, e => exact absurd e.symm z
  | a :: L, d, e =>
    have H := (List.pairwise_cons.mp d).1
    have lt (f : Ordinal.{u}) : x < ω ^ f ↔ a < f := by
      rw [← e]
      constructor
      · intro l; exact opw_lt.mp ((le_self_add : ω ^ a ≤ _).trans_lt l)
      · intro l
        refine sm_lt (φ := id) (P := fun _ => True) (lt := lte) (fun _ _ _ _ => lte_iff _ _) fun b hb => ?_
        rcases List.mem_cons.mp hb with rfl | hb
        exacts [l, (H b hb).trans_lt l]
    have p : x * ω ^ (ω ^ j : Ordinal.{u}) = ω ^ (ω ^ j * Order.succ (a / ω ^ j) : Ordinal.{u}) := by
      rw [← e, sm_mul (φ := id) H j, mul_succ]
      change ω ^ (a + ω ^ j) = _
      conv_lhs => rw [← Ordinal.div_add_mod a (ω ^ j), add_assoc]
      congr 2
      have := Ordinal.mod_lt a w.ne'
      rw [← opow_natCast] at this ⊢
      exact (isPrincipal_add_omega0_opow _).add_eq_right_of_le this le_rfl
    have lx : x < ω ^ (ω ^ j * Order.succ (a / ω ^ j) : Ordinal.{u}) := (lt _).mpr (Ordinal.lt_mul_succ_div a w.ne')
    have mx : Mult j (ω ^ (ω ^ j * Order.succ (a / ω ^ j) : Ordinal.{u})) := (mult_iff j _).mpr ⟨_, (not_lt_zero.elim ∘ fun e : Order.succ (a / ω ^ j) = 0 => e ▸ Order.lt_succ (a / ω ^ j)), rfl⟩
    have least (z : Ordinal.{u}) (hz : Mult j z) (l : x < z) : ω ^ (ω ^ j * Order.succ (a / ω ^ j) : Ordinal.{u}) ≤ z := by
      obtain ⟨q, -, rfl⟩ := (mult_iff j z).mp hz
      refine opow_le_opow_right omega0_pos (mul_le_mul_right (Order.succ_le_of_lt ?_) _)
      exact ml.mp ((Ordinal.mul_div_le _ _).trans_lt ((lt _).mp l))
    rw [p, IsMul]
    constructor
    · rintro rfl; exact .inr ⟨z, mx, lx, least⟩
    · rintro (⟨h, -⟩ | ⟨-, h1, h2, h3⟩)
      · exact absurd h z
      · exact le_antisymm (least y h1 h2) (h3 _ mx lx)

end LogicUnity.CrossRepo.OrdSys
