import Mathlib.SetTheory.Ordinal.Veblen
import LogicUnity.CrossRepo.RoadFoothillsTerms
import LogicUnity.CrossRepo.RoadFoothillsOneMark

/-!
# One alternation on ordinals

`mul_iff`: in every initial segment of the ordinals that contains `ε₀`, multiplication of
natural numbers is defined with order, sums and `x ↦ ω ^ x` by an existential statement followed
by universal quantifiers. The one universal condition says that two neighbouring terms of a
normal form have exponents `ω + q + n` and `q`.

`unmarked`: in sets closed under sums that contain `1`, one alternation finds the mark of
`RoadFoothillsOneMark` by itself.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsAlternation

open Ordinal RoadFoothillsTerms

/-! ### Progressions of exponents -/

/-- `z` begins with `ω ^ P`, ends with `1`, and any two neighbouring exponents `p ≥ q` in its
normal form satisfy `p = ω + q + n`. The quantifiers range below `δ`. -/
def Prog (δ : Ordinal.{0}) (n : ℕ) (P z : Ordinal.{0}) : Prop :=
  z < δ ∧ (∃ w < δ, w < ω ^ P ∧ z = ω ^ P + w) ∧ (∃ w < δ, z = w + 1) ∧
    ∀ u < δ, ∀ p < δ, ∀ q < δ, ∀ v < δ, q ≤ p → v < ω ^ q →
      z = u + ω ^ p + ω ^ q + v → p = ω + q + n

theorem le_opow (x : Ordinal.{0}) : x ≤ ω ^ x := right_le_opow _ one_lt_omega0

theorem split {P' z u p t : Ordinal.{0}} (hz : z < ω ^ P') (ht : t < ω ^ Order.succ p)
    (h : ω ^ P' + z = u + ω ^ p + t) :
    (∃ u', u = ω ^ P' + u' ∧ z = u' + ω ^ p + t) ∨ (p = P' ∧ z = t) := by
  rcases lt_or_ge u (ω ^ P') with hu | hu
  · right
    have hp : p = P' := by
      rcases lt_trichotomy p P' with h1 | h1 | h1
      · exfalso
        have h2 : ω ^ p < ω ^ P' := (opow_lt_opow_iff_right one_lt_omega0).2 h1
        have h3 : t < ω ^ P' :=
          ht.trans_le (opow_le_opow_right omega0_pos (Order.succ_le_of_lt h1))
        have h4 := isPrincipal_add_omega0_opow P' (isPrincipal_add_omega0_opow P' hu h2) h3
        exact absurd (h ▸ h4 : ω ^ P' + z < ω ^ P') (not_lt.2 (le_add_of_nonneg_right zero_le))
      · exact h1
      · exfalso
        have h2 : ω ^ P' < ω ^ p := (opow_lt_opow_iff_right one_lt_omega0).2 h1
        have h3 := isPrincipal_add_omega0_opow p h2 (hz.trans h2)
        have h4 : ω ^ p ≤ u + ω ^ p + t :=
          (le_add_self : ω ^ p ≤ u + ω ^ p).trans (le_add_of_nonneg_right zero_le)
        exact absurd (h ▸ h3 : u + ω ^ p + t < ω ^ p) (not_lt.2 h4)
    subst hp
    refine ⟨rfl, ?_⟩
    rw [add_omega0_opow hu] at h
    exact add_left_cancel h
  · left
    obtain ⟨u', rfl⟩ := exists_add_of_le hu
    refine ⟨u', rfl, ?_⟩
    rw [add_assoc, add_assoc] at h
    have := add_left_cancel h
    rw [this, add_assoc]

theorem top_eq {P Q w v : Ordinal.{0}} (hw : w < ω ^ P) (hv : v < ω ^ Q)
    (h : ω ^ P + w = ω ^ Q + v) : P = Q := by
  have h1 := log_form (c := 1) Nat.one_pos hw
  have h2 := log_form (c := 1) Nat.one_pos hv
  rw [Nat.cast_one, mul_one] at h1 h2
  rw [← h1, ← h2, h]

/-- The exponents of the progression. -/
theorem step_eq (m n : ℕ) :
    ω + (ω * (m : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0})) + n =
      ω * ((m + 1 : ℕ) : Ordinal.{0}) + ((n * (m + 1) : ℕ) : Ordinal.{0}) := by
  have h1 : ((m + 1 : ℕ) : Ordinal.{0}) = 1 + m := by rw [add_comm m 1]; push_cast; rfl
  rw [h1, mul_add, mul_one, Nat.mul_succ, Nat.cast_add]
  simp only [add_assoc]

theorem tail_lt {q v : Ordinal.{0}} {p : Ordinal.{0}} (hqp : q ≤ p) (hv : v < ω ^ q) :
    ω ^ q + v < ω ^ Order.succ p := by
  have h1 : ω ^ q < ω ^ Order.succ p :=
    (opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ_of_le hqp)
  exact isPrincipal_add_omega0_opow _ h1 (hv.trans h1)

section
variable {δ : Ordinal.{0}} (hδ : ∀ x < δ, ω ^ x < δ) (hadd : ∀ x < δ, ∀ y < δ, x + y < δ)
include hδ hadd

theorem exists_prog (h1 : (1 : Ordinal.{0}) < δ) (hω : ω < δ) (n : ℕ) (m : ℕ) :
    ∃ z, Prog δ n (ω * (m : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0})) z := by
  have h0 : (0 : Ordinal.{0}) < δ := zero_lt_one.trans h1
  induction m with
  | zero =>
    refine ⟨1, h1, ⟨0, h0, by simp, by simp⟩, ⟨0, h0, by simp⟩, ?_⟩
    intro u _ p _ q _ v _ _ _ h
    exfalso
    have h2 : (1 : Ordinal.{0}) ≤ u + ω ^ p :=
      (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)).trans le_add_self
    have h3 : u + ω ^ p < u + ω ^ p + ω ^ q := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    exact absurd h (((h2.trans_lt h3).trans_le (le_add_of_nonneg_right zero_le)).ne)
  | succ m ih =>
    obtain ⟨z, hz, ⟨w, hw, hwP, hzw⟩, ⟨w', hw', hzw'⟩, hall⟩ := ih
    rw [← step_eq]
    set P := ω * (m : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0}) with hP
    have hPδ : P < δ := (le_opow P).trans_lt
      (lt_of_le_of_lt (by rw [hzw]; exact le_add_of_nonneg_right zero_le) hz)
    have hnδ : (n : Ordinal.{0}) < δ := (natCast_lt_omega0 n).trans hω
    have hP' : ω + P + n < δ := hadd _ (hadd _ hω _ hPδ) _ hnδ
    have hlt : P < ω + P + n := by
      refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right zero_le)
      rw [hP]
      have h2 : ω + (ω * (m : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0})) =
          ω * ((m + 1 : ℕ) : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0}) := by
        have h1 : ((m + 1 : ℕ) : Ordinal.{0}) = 1 + m := by rw [add_comm m 1]; push_cast; rfl
        rw [h1, mul_add, mul_one, add_assoc]
      rw [h2]
      refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right zero_le)
      rw [cast_succ, mul_add, mul_one]
      exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 _)
    have hzP : z < ω ^ (ω + P + n) := by
      rw [hzw]
      have h2 : ω ^ P < ω ^ (ω + P + n) := (opow_lt_opow_iff_right one_lt_omega0).2 hlt
      exact isPrincipal_add_omega0_opow _ h2 (hwP.trans h2)
    refine ⟨ω ^ (ω + P + n) + z, hadd _ (hδ _ hP') _ hz, ⟨z, hz, hzP, rfl⟩,
      ⟨ω ^ (ω + P + n) + w', hadd _ (hδ _ hP') _ hw', by rw [hzw']; simp only [add_assoc]⟩, ?_⟩
    intro u hu p hp q hq v hv hqp hvq h
    rw [add_assoc _ (ω ^ q)] at h
    rcases split hzP (tail_lt hqp hvq) h with ⟨u', rfl, h2⟩ | ⟨rfl, h2⟩
    · rw [← add_assoc] at h2
      exact hall u' (lt_of_le_of_lt le_add_self hu) p hp q hq v hv hqp hvq h2
    · rw [hzw] at h2
      rw [← top_eq hwP hvq h2]

omit hδ hadd in
theorem prog_exponent {n : ℕ} (hn : 1 ≤ n) (z : Ordinal.{0}) :
    ∀ P, Prog δ n P z → ∃ m : ℕ, P = ω * (m : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0}) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rintro P ⟨hz, ⟨w, hw, hwP, rfl⟩, ⟨w', hw', hs⟩, hall⟩
    have hPz : ω ^ P ≤ ω ^ P + w := le_add_of_nonneg_right zero_le
    have hPδ : P < δ := (le_opow P).trans_lt (hPz.trans_lt hz)
    rcases eq_or_ne w 0 with rfl | hw0
    · refine ⟨0, ?_⟩
      rw [add_zero] at hs
      have : P = 0 := by
        by_contra hP
        have h1 : w' < ω ^ P := by rw [hs]; exact lt_add_of_pos_right _ zero_lt_one
        have h2 : (1 : Ordinal.{0}) < ω ^ P := by
          have := (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hP)
          rwa [opow_zero] at this
        exact absurd (isPrincipal_add_omega0_opow P h1 h2) (hs ▸ lt_irrefl _)
      rw [this]; simp
    · obtain ⟨q, c, r, hc, hr, hwq, hq⟩ := form hw0
      have hqle : ω ^ q ≤ w := by rw [hq]; exact opow_log_le_self ω hw0
      have hqP : q ≤ P := ((opow_lt_opow_iff_right one_lt_omega0).1 (hqle.trans_lt hwP)).le
      have hqδ : q < δ := hqP.trans_lt hPδ
      have hrδ : r < δ := lt_trans (by rw [hwq]; exact rest_lt hc hr) hw
      have h0δ : (0 : Ordinal.{0}) < δ := lt_of_le_of_lt zero_le hw
      have hc1 : c = 1 := by
        by_contra hc1
        obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 + 1 := ⟨c - 2, by omega⟩
        have h1 : ω ^ P + w = (ω ^ P + ω ^ q * d) + ω ^ q + ω ^ q + r := by
          rw [hwq, cast_succ (d + 1), cast_succ d, mul_add, mul_add, mul_one]
          simp only [add_assoc]
        have h2 := hall (ω ^ P + ω ^ q * d) (lt_of_le_of_lt ?_ hz) q hqδ q hqδ r hrδ le_rfl hr h1
        · have h3 : q < ω + q + n :=
            lt_of_le_of_lt le_add_self (lt_add_of_pos_right _ (by exact_mod_cast hn))
          exact absurd h2 h3.ne
        · rw [h1, add_assoc, add_assoc]
          exact le_add_of_nonneg_right zero_le
      subst hc1
      rw [Nat.cast_one, mul_one] at hwq
      have hPq : P = ω + q + n :=
        hall 0 h0δ P hPδ q hqδ r hrδ hqP hr (by rw [zero_add, hwq, add_assoc])
      have hwz : w < ω ^ P + w := lt_of_lt_of_le hwP hPz
      suffices key : Prog δ n q w by
        obtain ⟨m, hm⟩ := ih w hwz q key
        exact ⟨m + 1, by rw [hPq, hm, step_eq]⟩
      refine ⟨hw, ⟨r, hrδ, hr, hwq⟩, ?_, ?_⟩
      · have h1 : ω ^ P ≤ w' := by
          have h2 : ω ^ P < w' + 1 := by
            rw [← hs]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 hw0)
          exact Order.lt_add_one_iff.1 h2
        obtain ⟨w'', rfl⟩ := exists_add_of_le h1
        rw [add_assoc] at hs
        exact ⟨w'', lt_of_le_of_lt le_add_self hw', add_left_cancel hs⟩
      · intro u hu p hp q' hq' v hv hqp hvq h
        refine hall (ω ^ P + u) (lt_of_le_of_lt ?_ hz) p hp q' hq' v hv hqp hvq ?_
        · have : u ≤ w := by
            rw [h, add_assoc, add_assoc]; exact le_add_of_nonneg_right zero_le
          exact add_le_add_right this _
        · rw [h]; simp only [add_assoc]

/-- **Multiplication with one alternation.** `L` is a limit or `0`, and two progressions start
at `L + k` and `L + m`. -/
theorem mul_iff (hω : ω < δ) {n : ℕ} (hn : 1 ≤ n) (m k : ℕ) :
    (∃ L < δ, ∃ z z', (∀ y < δ, y + 1 ≠ L) ∧ Prog δ n (L + k) z ∧ Prog δ 1 (L + m) z') ↔
      k = n * m := by
  constructor
  · rintro ⟨L, hL, z, z', hlim, h1, h2⟩
    obtain ⟨a, ha⟩ := prog_exponent hn z _ h1
    obtain ⟨b, hb⟩ := prog_exponent le_rfl z' _ h2
    obtain ⟨r, hr⟩ := lt_omega0.1 (mod_lt L omega0_ne_zero)
    have hLr : L = ω * (L / ω) + r := by conv_lhs => rw [← div_add_mod L ω, hr]
    have hr0 : r = 0 := by
      by_contra hr0
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [cast_succ, ← add_assoc] at hLr
      refine hlim (ω * (L / ω) + s) ?_ hLr.symm
      refine lt_of_le_of_lt ?_ hL
      conv_rhs => rw [hLr]
      exact le_add_of_nonneg_right zero_le
    rw [hr0, Nat.cast_zero, add_zero] at hLr
    rw [hLr] at ha hb
    have h3 := RoadFoothillsExp.uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) ha
    have h4 := RoadFoothillsExp.uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) hb
    have h5 : k = n * a := by exact_mod_cast h3.2
    have h6 : m = 1 * b := by exact_mod_cast h4.2
    have h7 : a = b := by exact_mod_cast h3.1.symm.trans h4.1
    rw [h5, h6, h7, one_mul]
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_prog hδ hadd (one_lt_omega0.trans hω) hω n m
    obtain ⟨z', hz'⟩ := exists_prog hδ hadd (one_lt_omega0.trans hω) hω 1 m
    rw [one_mul] at hz'
    refine ⟨ω * m, ?_, z, z', ?_, hz, hz'⟩
    · obtain ⟨w, -, -, hw⟩ := hz.2.1
      have h1 : ω ^ (ω * (m : Ordinal.{0}) + ((n * m : ℕ) : Ordinal.{0})) ≤ z := by
        rw [hw]; exact le_add_of_nonneg_right zero_le
      exact ((le_add_of_nonneg_right zero_le).trans ((le_opow _).trans h1)).trans_lt hz.1
    · intro y _ h
      obtain ⟨b, hb⟩ := lt_omega0.1 (mod_lt y omega0_ne_zero)
      have h1 : ω * (y / ω) + ((b + 1 : ℕ) : Ordinal.{0}) = ω * m + ((0 : ℕ) : Ordinal.{0}) := by
        rw [cast_succ, ← add_assoc, ← hb, div_add_mod, h, Nat.cast_zero, add_zero]
      have h2 := (RoadFoothillsExp.uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) h1).2
      exact absurd (by exact_mod_cast h2) (Nat.succ_ne_zero b)

end

/-- The case of the ordinals below any epsilon number. -/
theorem mul_iff_epsilon (o : Ordinal.{0}) {n : ℕ} (hn : 1 ≤ n) (m k : ℕ) :
    (∃ L < ε_ o, ∃ z z', (∀ y < ε_ o, y + 1 ≠ L) ∧ Prog (ε_ o) n (L + k) z ∧
      Prog (ε_ o) 1 (L + m) z') ↔ k = n * m := by
  refine mul_iff (fun x hx => ?_) (fun x hx y hy => ?_) (omega0_lt_epsilon o) hn m k
  · rw [← omega0_opow_epsilon o]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx
  · have h := isPrincipal_add_omega0_opow (ε_ o)
    rw [omega0_opow_epsilon] at h
    exact h hx hy

/-! ### The mark found by itself -/


section

open RoadFoothillsSums RoadFoothillsOneMark

/-- As in `RoadFoothillsOneMark`, with an arbitrary point `s` for the mark. -/
def SmallFor (M : AddSubmonoid Ordinal.{0}) (s x : Ordinal.{0}) : Prop :=
  ∃ u ∈ M, x < u + s ∧ x + s = u + s + s

/-- `s` swallows everything below it, and then an existential statement. -/
def ShowsFree (M : AddSubmonoid Ordinal.{0}) (j : ℕ) : Prop :=
  ∃ s ∈ M, (∀ x ∈ M, x < s → x + s = s) ∧
    ∃ x ∈ M, ∃ z ∈ M, s + x = x ∧ SmallFor M s x ∧ SmallFor M s z ∧ z + s = x + (j + 1) • s

/-- One alternation reads the differences of `D`, without any mark. -/
theorem unmarked {D : Set ℕ} (hD : ∀ a ∈ D, 1 ≤ a) (j : ℕ) :
    ShowsFree (RoadFoothillsOneMark.mon D) j ↔ ∃ a ∈ D, a + j ∈ D := by
  rw [← RoadFoothillsOneMark.shows_iff hD]
  constructor
  · rintro ⟨s, hs, hall, x, hx, z, hz, h0, h1, h2, h3⟩
    have hsy : s = y := by
      obtain ⟨n, a, r, hok, rfl⟩ := hs
      obtain ⟨n', a', r', -, rfl⟩ := hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · exfalso
          have hr : r ≤ 1 := by
            by_contra hr
            have h4 := hall (v 0 0 1) ⟨0, 0, 1, Or.inl le_rfl, rfl⟩ (v_lt.2 (by omega))
            rw [add_fin, v_inj] at h4; omega
          obtain ⟨_, ⟨m, b, q, -, rfl⟩, h4, h5⟩ := h1
          rw [add_fin] at h4 h5
          rw [add_fin, add_fin, v_inj] at h5
          rw [v_lt] at h4
          omega
        · by_contra hne
          have hr : 1 ≤ r := by
            rcases hok with h | ⟨-, h⟩ | ⟨h, -⟩ <;> omega
          have hlt : y < v 0 a r := by
            unfold y at hne ⊢
            rw [v_inj] at hne
            exact v_lt.2 (by omega)
          have h4 := hall y (y_mem D) hlt
          unfold y at h4
          rw [add_mid _ _ _ _ _ ha, v_inj] at h4; omega
      · exfalso
        rcases Nat.eq_zero_or_pos n' with rfl | hn'
        · have h5 : v n a r ≤ v n a r + v 0 a' r' := le_add_of_nonneg_right zero_le
          rw [h0] at h5
          exact absurd (v_lt_of_n hn a' r' a r) (not_lt.2 h5)
        · rw [add_top _ _ _ _ _ _ hn', v_inj] at h0; omega
    subst hsy
    exact ⟨x, hx, z, hz, h0, h1, h2, h3⟩
  · rintro ⟨x, hx, z, hz, h0, h1, h2, h3⟩
    exact ⟨y, y_mem D, fun w hw hlt => below hw hlt, x, hx, z, hz, h0, h1, h2, h3⟩

end

end LogicUnity.CrossRepo.RoadFoothillsAlternation

#print axioms LogicUnity.CrossRepo.RoadFoothillsAlternation.mul_iff_epsilon
#print axioms LogicUnity.CrossRepo.RoadFoothillsAlternation.unmarked
