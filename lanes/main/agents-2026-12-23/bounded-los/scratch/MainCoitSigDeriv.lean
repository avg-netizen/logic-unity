import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigBounded
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartOrder

/-!
# A hierarchy of limits over the club filter

`Der k a`: a is a limit of limits … of limits, k times. In the ordinals this says that a is a multiple of ω^k
and not 0 (`der_iff`). The rule `derRule`: the next set consists of the limits that are limits of every large set
which occurred before. `H_low`, `H_high`: over the clubs of a regular uncountable θ the set with the number b < θ consists of the
limits below b, and the set with the number θ + j consists of the nonzero multiples of ω^(j+1) below θ + j.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open MainCoit (ClubIn clubs)
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false

universe u v

/-- Limits, limits of limits, … -/
def Der {A : Type v} [LinearOrder A] : ℕ → A → Prop
  | 0, a => ∃ y, y < a
  | k+1, a => (∃ y, y < a) ∧ ∀ y, y < a → ∃ z, z < a ∧ y < z ∧ Der k z

local postfix:max "↟" => Fin.castSucc

def derF {n : ℕ} : ℕ → Fin n → Lset.BoundedFormula Empty n
  | 0, i => exB i fun _ => notF .falsum
  | k+1, i => andF (exB i fun _ => notF .falsum)
      (allB i fun y => exB i↟ fun z => andF (ltF y↟ z) (derF k z))

theorem derF_bdd : ∀ (k : ℕ) {n : ℕ} (i : Fin n), Bdd (derF k i)
  | 0, _, i => Bdd.ex i (φ := fun _ => notF .falsum) Bdd.bot.not
  | k+1, _, i => (Bdd.ex i (φ := fun _ => notF .falsum) Bdd.bot.not).and
      (.all i (Bdd.ex i↟ (φ := fun z => andF (ltF (Fin.last _)↟ z) (derF k z)) ((Bdd.lt _ _).and (derF_bdd k _))))

theorem sat_derF {A : Type v} [LinearOrder A] (C : A → A → Prop) (P : A → Prop) : ∀ (k : ℕ) {n : ℕ} (i : Fin n)
    (v : Fin n → A), Sat C P (derF k i) v ↔ Der k (v i)
  | 0, _, i, v => by simp only [derF, sat_exB, sat_notF, sat_bot, not_false_eq_true, and_true, Der]
  | k+1, _, i, v => by
    simp only [derF, sat_andF, sat_exB, sat_allB, sat_notF, sat_bot, not_false_eq_true, and_true, Der, sat_lt,
      sat_derF C P k, Fin.snoc_last, Fin.snoc_castSucc]

/-- **In the ordinals these are the nonzero multiples of ω^k.** -/
theorem der_iff : ∀ (k : ℕ) (a : Ordinal.{u}), Der k a ↔ a ≠ 0 ∧ W k ∣ a
  | 0, a => by
    have : W.{u} 0 ∣ a := by rw [W, pow_zero]; exact one_dvd a
    simp only [Der, this, and_true]
    exact ⟨fun ⟨y, h⟩ e => not_lt_zero (e ▸ h), fun h => ⟨0, pos_iff_ne_zero.mpr h⟩⟩
  | k+1, a => by
    simp only [Der, der_iff k]
    have p := W_pos.{u} k
    constructor
    · rintro ⟨⟨y0, h0⟩, lim⟩
      have nz : a ≠ 0 := fun e => not_lt_zero (e ▸ h0)
      refine ⟨nz, ?_⟩
      have e := div_add_mod a (W k)
      have r0 : a % W k = 0 := by
        by_contra ne
        have l : W k * (a / W k) < a := by
          conv_rhs => rw [← e]
          exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr ne)
        obtain ⟨z, hz, l', -, c, rfl⟩ := lim _ l
        have l1 := (mul_lt_mul_iff_right₀ p).mp l'
        exact absurd l1 (not_lt.mpr ((mul_le_iff_le_div (W_ne k)).mp hz.le))
      rw [r0, add_zero] at e
      have pre : ω ∣ a / W k := by
        rw [← isSuccPrelimit_iff_omega0_dvd, Order.isSuccPrelimit_iff_succ_lt]
        intro q hq
        have l : W k * q < a := by rw [← e]; exact (mul_lt_mul_iff_right₀ p).mpr hq
        obtain ⟨z, hz, l', -, c, rfl⟩ := lim _ l
        have l1 := (mul_lt_mul_iff_right₀ p).mp l'
        rw [← e] at hz
        exact lt_of_le_of_lt (Order.succ_le_of_lt l1) ((mul_lt_mul_iff_right₀ p).mp hz)
      rw [W_succ, ← e]
      exact mul_dvd_mul_left _ pre
    · rintro ⟨nz, c, rfl⟩
      refine ⟨⟨0, pos_iff_ne_zero.mpr nz⟩, fun y hy => ?_⟩
      rw [W_succ, mul_assoc] at hy ⊢
      have q : y / W k < ω * c := (lt_mul_iff_div_lt (W_ne k)).mp hy
      have pre : Order.IsSuccPrelimit (ω * c) := isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)
      refine ⟨W k * Order.succ (y / W k), (mul_lt_mul_iff_right₀ p).mpr (Order.isSuccPrelimit_iff_succ_lt.mp pre _ q),
        lt_mul_succ_div y (W_ne k), (mul_pos p (Order.bot_lt_succ _)).ne', dvd_mul_right _ _⟩

theorem Der.down {k l : ℕ} (h : k ≤ l) {a : Ordinal.{u}} (d : Der l a) : Der k a :=
  (der_iff k a).mpr ⟨((der_iff l a).mp d).1, (W_dvd h).trans ((der_iff l a).mp d).2⟩

/-- `Der` does not change under initial embeddings. -/
theorem der_initial {A B : Type v} [LinearOrder A] [LinearOrder B] {e : A → B} (he : StrictMono e)
    (init : ∀ a b, b < e a → ∃ a', b = e a') (k : ℕ) (a : A) : Der k a ↔ Der k (e a) := by
  have := bdd_initial (C := fun _ _ => False) (P := fun _ => False) (C' := fun _ _ => False) (P' := fun _ => False)
    he init (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (derF_bdd k (0 : Fin 1)) fun _ => a
  simpa only [sat_derF, Function.comp_apply] using this

/-! ### The rule -/

/-- The rule: limits that are limits of all earlier large sets. -/
def derRule : Lset.BoundedFormula Empty 1 :=
  andF (derF 1 0) (.all (.imp (bigF (Fin.last 1))
    (allB (0 : Fin 1)↟ fun y => exB (0 : Fin 1)↟↟ fun z => andF (ltF y↟ z) (memF z (Fin.last 1)↟↟))))

theorem sat_derRule {A : Type v} [LinearOrder A] (C : A → A → Prop) (P : A → Prop) (v : Fin 1 → A) :
    Sat C P derRule v ↔ Der 1 (v 0) ∧ ∀ c, P c → ∀ y, y < v 0 → ∃ z, z < v 0 ∧ y < z ∧ C z c := by
  simp only [derRule, sat_andF, sat_derF, sat_all, sat_imp, sat_big, sat_allB, sat_exB, sat_lt, sat_mem,
    Fin.snoc_last, Fin.snoc_castSucc]

variable {θ : Cardinal.{u}}

/-- The hierarchy of limits over the clubs of θ. -/
def H (θ : Cardinal.{u}) : Ordinal.{u} → Set Ordinal.{u} := hier derRule (clubs θ)

theorem H_iff (a b : Ordinal.{u}) : a ∈ H θ b ↔ a < b ∧ Der 1 a ∧
    ∀ c < b, H θ c ∈ clubs θ → ∀ y < a, ∃ z < a, y < z ∧ z ∈ H θ c := by
  rw [H, hier_eq]
  constructor
  · rintro ⟨h, s⟩
    obtain ⟨d, l⟩ := (sat_derRule _ _ _).mp s
    refine ⟨h, (der_initial (e := fun x : Iio b => x.1) (fun _ _ h => h)
      (fun a y hy => ⟨⟨y, lt_trans hy a.2⟩, rfl⟩) 1 ⟨a, h⟩).mp d, fun c hc big y hy => ?_⟩
    obtain ⟨z, z1, z2, z3⟩ := l ⟨c, hc⟩ big ⟨y, hy.trans h⟩ hy
    exact ⟨z.1, z1, z2, z3⟩
  · rintro ⟨h, d, l⟩
    refine ⟨h, (sat_derRule _ _ _).mpr ⟨(der_initial (e := fun x : Iio b => x.1) (fun _ _ h => h)
      (fun a y hy => ⟨⟨y, lt_trans hy a.2⟩, rfl⟩) 1 ⟨a, h⟩).mpr d, fun c big y hy => ?_⟩⟩
    obtain ⟨z, z1, z2, z3⟩ := l c.1 c.2 big y.1 hy
    exact ⟨⟨z, z1.trans h⟩, z1, z2, z3⟩

/-- The part of a set of ordinals below θ is in the club filter iff the set contains a club. -/
theorem club_iff (r : θ.IsRegular) (h : ℵ₀ < θ) (X : Set Ordinal.{u}) :
    {x : Pt θ | (x : Ordinal.{u}) ∈ X} ∈ club r h ↔ X ∈ clubs θ := by
  rw [mem_club]
  constructor
  · rintro ⟨C, hC, sub⟩
    refine ⟨(fun x : Pt θ => x.1) '' C, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · convert hC using 1
      ext x
      exact ⟨fun ⟨y, hy, e⟩ => Subtype.ext e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact sub hx
  · rintro ⟨C, hC, sub⟩
    exact ⟨_, hC.2, fun x hx => sub hx⟩

/-- A set bounded below θ is not large. -/
theorem not_clubs (r : θ.IsRegular) (h : ℵ₀ < θ) {c : Ordinal.{u}} (hc : c < θ.ord) {X : Set Ordinal.{u}}
    (hX : X ⊆ Iio c) : X ∉ clubs θ := by
  rw [← club_iff r h]
  intro m
  have := club_neBot r h
  have t : Ioi (⟨c, hc⟩ : Pt θ) ∈ club r h := mem_club.mpr ⟨_, SubtleOmega.isClub_tail h _, subset_rfl⟩
  obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem m t)
  exact lt_asymm (show (x : Ordinal.{u}) < c from hX h1) h2

theorem H_sub (b : Ordinal.{u}) : H θ b ⊆ Iio b := fun a h => ((H_iff a b).mp h).1

/-- Below θ + ω a limit is at most θ. -/
theorem limit_le {j : ℕ} {a : Ordinal.{u}} (h : a < θ.ord + j) (d : Der 1 a) : a ≤ θ.ord := by
  by_contra l
  obtain ⟨c, rfl⟩ := le_iff_exists_add.mp (not_le.mp l).le
  have hc := (add_lt_add_iff_left _).mp h
  obtain ⟨n, rfl⟩ := lt_omega0.mp (hc.trans (natCast_lt_omega0 j))
  cases n with
  | zero => exact l (by simp)
  | succ n =>
    have y : θ.ord + (n : Ordinal.{u}) < θ.ord + (n+1 : ℕ) :=
      (add_lt_add_iff_left _).mpr (by exact_mod_cast Nat.lt_succ_self n)
    obtain ⟨z, h1, h2, -⟩ := d.2 _ y
    have : z < Order.succ (θ.ord + (n : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one, add_assoc]; exact_mod_cast h1
    exact absurd (Order.lt_succ_iff.mp this) (not_le.mpr h2)

variable (r : θ.IsRegular) (h : ℵ₀ < θ)
include r h

/-- **Before θ: the limits.** -/
theorem H_low {b : Ordinal.{u}} (hb : b ≤ θ.ord) (a : Ordinal.{u}) : a ∈ H θ b ↔ a < b ∧ Der 1 a := by
  rw [H_iff]
  refine and_congr_right fun _ => and_iff_left fun c hc big => ?_
  exact absurd big (not_clubs r h (hc.trans_le hb) (H_sub c))

/-- The multiples of ω^k are large. -/
theorem der_large (k : ℕ) {X : Set Ordinal.{u}} (hX : ∀ a < θ.ord, Der k a → a ∈ X) : X ∈ clubs θ := by
  rw [← club_iff r h]
  have t : Ioi (⟨0, lt_of_le_of_lt zero_le (W_lt h 0)⟩ : Pt θ) ∈ club r h :=
    mem_club.mpr ⟨_, SubtleOmega.isClub_tail h _, subset_rfl⟩
  refine Filter.mem_of_superset (Filter.inter_mem (mem_club.mpr ⟨_, club_mult h k, subset_rfl⟩) t) ?_
  rintro x ⟨h1, h2⟩
  have h2 : (0 : Ordinal.{u}) < x := h2
  exact hX _ x.2 ((der_iff k _).mpr ⟨h2.ne', h1⟩)

/-- **From θ on: one more limit at each step.** -/
theorem H_high (j : ℕ) : ∀ a, a ∈ H θ (θ.ord + j) ↔ a < θ.ord + j ∧ Der (j+1) a := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro a
    rw [H_iff]
    refine and_congr_right fun ha => ?_
    constructor
    · rintro ⟨d, l⟩
      cases j with
      | zero => exact d
      | succ i =>
        refine ⟨d.1, fun y hy => ?_⟩
        have big : H θ (θ.ord + i) ∈ clubs θ := der_large r h (i+1) fun a ha d =>
          (ih i (Nat.lt_succ_self i) a).mpr ⟨ha.trans_le le_self_add, d⟩
        obtain ⟨z, h1, h2, h3⟩ := l _ ((add_lt_add_iff_left _).mpr (by exact_mod_cast Nat.lt_succ_self i)) big y hy
        exact ⟨z, h1, h2, ((ih i (Nat.lt_succ_self i) z).mp h3).2⟩
    · intro d
      have d1 : Der 1 a := d.down (Nat.succ_le_succ (Nat.zero_le j))
      refine ⟨d1, fun c hc big y hy => ?_⟩
      have at' : θ.ord ≤ c := by
        by_contra l
        exact not_clubs r h (not_le.mp l) (H_sub c) big
      obtain ⟨e, rfl⟩ := le_iff_exists_add.mp at'
      have he := (add_lt_add_iff_left _).mp hc
      obtain ⟨i, rfl⟩ := lt_omega0.mp (he.trans (natCast_lt_omega0 j))
      have hi : i < j := by exact_mod_cast he
      obtain ⟨z, h1, h2, h3⟩ := (d.down (Nat.succ_le_succ (Nat.succ_le_of_lt hi)) : Der (i+2) a).2 y hy
      exact ⟨z, h1, h2, (ih i hi z).mpr ⟨(h1.trans_le (limit_le ha d1)).trans_le le_self_add, h3⟩⟩

/-- A set of the hierarchy is large iff its number is not below θ. -/
theorem H_large_iff {j : ℕ} {b : Ordinal.{u}} (hb : b < θ.ord + j) : H θ b ∈ clubs θ ↔ θ.ord ≤ b := by
  constructor
  · intro big
    by_contra l
    exact not_clubs r h (not_le.mp l) (H_sub b) big
  · intro l
    obtain ⟨e, rfl⟩ := le_iff_exists_add.mp l
    obtain ⟨i, rfl⟩ := lt_omega0.mp (((add_lt_add_iff_left _).mp hb).trans (natCast_lt_omega0 j))
    exact der_large r h (i+1) fun a ha d => (H_high r h i a).mpr ⟨ha.trans_le le_self_add, d⟩

end LogicUnity.CrossRepo.MainCoitPart
