import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic

/-!
# Two commuting increasing maps: equal pictures on two points, different ones on three

For an irrational `θ > 0` order the pairs `(n, m)` of natural numbers by `n + m θ`. This is a
well-order of type `ω` (`below_finite`, `val_inj`), and `f (n, m) = (n + 1, m)`,
`g (n, m) = (n, m + 1)` are commuting increasing maps without fixed points. The word `f^a g^b` is
the addition of `(a, b)`.

* `two_points`: for any set of words, the signed patterns on two points are the same for all `θ`.
* `three_points`: for `θ < θ'` there are two words `f^n`, `g^m` such that `g^m x < f^n x` for all `x`
  in the first order and `f^n x < g^m x` for all `x` in the second.

So equal patterns of all words on two points say nothing about three points. General facts about
increasing maps; nothing here is about tapes or movers.
-/

namespace LogicUnity.CrossRepo.RoadFoothills.TwoMaps

noncomputable def val (θ : ℝ) (p : ℕ × ℕ) : ℝ := p.1 + p.2 * θ

variable {θ θ' : ℝ}

theorem val_add (p q : ℕ × ℕ) : val θ (p + q) = val θ p + val θ q := by
  simp only [val, Prod.fst_add, Prod.snd_add, Nat.cast_add]; ring

theorem val_inj (h : Irrational θ) : Function.Injective (val θ) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  simp only [val] at e
  by_cases bd : b = d
  · subst bd; simpa using e
  · refine absurd ?_ h
    have : ((b:ℝ) - d) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast bd)
    refine ⟨((c:ℚ) - a) / ((b:ℚ) - d), ?_⟩
    push_cast
    rw [div_eq_iff this]; linarith

theorem below_finite (h : 0 < θ) (c : ℝ) : {p | val θ p < c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt c
  obtain ⟨M, hM⟩ := exists_nat_gt (c / θ)
  refine ((Set.finite_Iio N).prod (Set.finite_Iio M)).subset ?_
  rintro ⟨a, b⟩ hp
  simp only [val, Set.mem_setOf_eq] at hp
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : 0 ≤ (b:ℝ) * θ := by positivity
  constructor
  · exact_mod_cast (show (a:ℝ) < N by linarith)
  · have : (b:ℝ) < c / θ := by rw [lt_div_iff₀ h]; linarith
    exact_mod_cast this.trans hM

/-- The order is well-founded. -/
theorem wellFounded (h : 0 < θ) : WellFounded fun p q => val θ p < val θ q := by
  refine WellFounded.wellFounded_iff_has_min.mpr fun S ⟨x, hx⟩ => ?_
  by_cases e : ∃ y ∈ S, val θ y < val θ x
  · obtain ⟨m, hm, hl⟩ := Set.exists_min_image (S ∩ {p | val θ p < val θ x}) (val θ)
      ((below_finite h _).subset Set.inter_subset_right) (by obtain ⟨y, a, b⟩ := e; exact ⟨y, a, b⟩)
    exact ⟨m, hm.1, fun y hy l => absurd (hl y ⟨hy, l.trans hm.2⟩) (not_le.mpr l)⟩
  · push Not at e; exact ⟨x, hx, fun y hy => not_lt.mpr (e y hy)⟩

theorem word_strictMono (w : ℕ × ℕ) {p q : ℕ × ℕ} (h : val θ p < val θ q) :
    val θ (p + w) < val θ (q + w) := by rw [val_add, val_add]; linarith

/-- The signed pattern `E` for the words in `W` occurs on two points `P 0 < P 1`. -/
def Shows (θ : ℝ) (W : Set (ℕ × ℕ)) (E : Fin 2 → Fin 2 → Set (ℕ × ℕ)) : Prop :=
  ∃ P : Fin 2 → ℕ × ℕ, val θ (P 0) < val θ (P 1) ∧ ∀ i j, ∀ w ∈ W, P i + w = P j ↔ w ∈ E i j

theorem shows_imp (h : 0 < θ) (h' : 0 < θ') {W E} (s : Shows θ W E) : Shows θ' W E := by
  obtain ⟨P, lt, hP⟩ := s
  have nn : ∀ {t : ℝ}, 0 < t → ∀ w, 0 ≤ val t w := fun ht w => by unfold val; positivity
  have back : ∀ w, P 1 + w ≠ P 0 := fun w e => by
    have := congrArg (val θ) e; rw [val_add] at this; linarith [nn h w]
  by_cases ex : ∃ w, P 0 + w = P 1
  · obtain ⟨w, e⟩ := ex
    refine ⟨P, ?_, hP⟩
    have w0 : w ≠ 0 := by rintro rfl; rw [add_zero] at e; rw [e] at lt; exact lt.false
    have pos : 0 < val θ' w := by
      obtain ⟨a, b⟩ := w
      unfold val
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have hb : 0 < b := Nat.pos_of_ne_zero fun hb => w0 (by rw [hb]; rfl)
        positivity
      · have : (0:ℝ) < a := by exact_mod_cast ha
        have : 0 ≤ (b:ℝ) * θ' := by positivity
        simp only; linarith
    rw [← e, val_add]; linarith
  · push Not at ex
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / θ')
    have hM' : 1 < M * θ' := by rwa [div_lt_iff₀ h'] at hM
    refine ⟨![(1, 0), (0, M)], by simp [val]; linarith, fun i j w hw => ?_⟩
    rw [← hP i j w hw]
    have self : ∀ x : ℕ × ℕ, x + w = x ↔ w = 0 := fun x => by simp
    have m0 : 0 < M := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hM'; norm_num at hM'
    fin_cases i <;> fin_cases j
    · exact (self _).trans (self _).symm
    · refine iff_of_false (fun e => ?_) (ex w)
      have := congrArg Prod.fst e
      simp at this
    · refine iff_of_false (fun e => ?_) (back w)
      have := congrArg Prod.snd e
      simp at this; omega
    · exact (self _).trans (self _).symm

theorem two_points (h : 0 < θ) (h' : 0 < θ') (W E) : Shows θ W E ↔ Shows θ' W E :=
  ⟨shows_imp h h', shows_imp h' h⟩

theorem three_points (h : 0 < θ) (lt : θ < θ') : ∃ n m : ℕ, ∀ p : ℕ × ℕ,
    val θ (p + (0, m)) < val θ (p + (n, 0)) ∧ val θ' (p + (n, 0)) < val θ' (p + (0, m)) := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn lt
  have q0 : (0:ℚ) < q := by exact_mod_cast h.trans h1
  have d0 : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have num : ((q.num.toNat : ℕ) : ℝ) = q * q.den := by
    have a : ((q.num.toNat : ℤ)) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr q0).le
    have b : (q:ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have a' : (((q.num.toNat : ℕ) : ℤ) : ℝ) = (q.num : ℝ) := by rw [a]
    rw [b, ← a', Int.cast_natCast]
  refine ⟨q.num.toNat, q.den, fun p => ?_⟩
  simp only [val_add]
  simp only [val, num]
  constructor <;> push_cast <;> nlinarith

end LogicUnity.CrossRepo.RoadFoothills.TwoMaps

#print axioms LogicUnity.CrossRepo.RoadFoothills.TwoMaps.two_points
#print axioms LogicUnity.CrossRepo.RoadFoothills.TwoMaps.three_points
#print axioms LogicUnity.CrossRepo.RoadFoothills.TwoMaps.wellFounded
#print axioms LogicUnity.CrossRepo.RoadFoothills.TwoMaps.val_inj
