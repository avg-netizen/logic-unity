import LogicUnity.CrossRepo.RealizeLaverLimit

/-!
# Exact finite information retained by an inverse-limit translation

At level n the logarithm of the row period is exactly the input level
seen by left application or by left composition. These logarithms run
backwards under composition and rise by at most one at each step.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppMovingObserver
open RealizeQiComparison (prev_first)

variable (x y z : Point)

theorem has_width (n : ℕ) :
    ∃ k ≤ n, FirstHit (2^n) (x.val n) (2^k) := by
  obtain ⟨a,b⟩ := range x n
  obtain ⟨p,h⟩ := firstHit_any_row a b
  have d := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ a b h
  obtain ⟨k,l,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  exact ⟨k,l,h⟩

noncomputable def width (n : ℕ) := (has_width x n).choose

theorem width_le (n : ℕ) : width x n ≤ n := (has_width x n).choose_spec.1

theorem hit (n : ℕ) : FirstHit (2^n) (x.val n) (2^(width x n)) :=
  (has_width x n).choose_spec.2

theorem width_eq {n k : ℕ} (p : FirstHit (2^n) (x.val n) (2^k)) :
    width x n = k :=
  (Nat.pow_right_injective (by decide : 2 ≥ 2)) (firstHit_unique (hit x n) p)

theorem width_congr {n : ℕ} (e : x.val n = y.val n) : width x n = width y n :=
  width_eq x (by rw [e];exact hit _ _)

theorem width_succ (n : ℕ) : width x (n+1) ≤ width x n + 1 := by
  obtain ⟨a,h⟩ := x.prop (n+1)
  have p := hit x n
  have q := hit x (n+1)
  rw [←h _ (Nat.le_succ n)] at p
  rw [←h _ le_rfl] at q
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_succ,Nat.mul_comm]
  exact period_next p q

theorem translate (n : ℕ) :
    (app x y).val n = value (2^n) (x.val n) (y.val (width x n)) := by
  rw [app_at,← project y (width_le x n)]
  obtain ⟨a,b⟩ := range x n
  obtain ⟨c,d⟩ := range y n
  have h := hit x n
  rcases b.eq_or_lt with e|l
  · rw [e] at h
    rw [firstHit_unique h (firstHit_top_row (Nat.two_pow_pos n)),positiveResidue_identity c d]
  · exact (value_source _).period_mod a l h.1 h.2.2.1 c d

theorem strict_at (n : ℕ) (l : y.val (width x n) < z.val (width x n)) :
    (app x y).val n < (app x z).val n := by
  rw [translate,translate]
  obtain ⟨a,b⟩ := range x n
  obtain ⟨c,d⟩ := range y (width x n)
  obtain ⟨g,k⟩ := range z (width x n)
  rcases b.eq_or_lt with e|m
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (width_le x n)
    rwa [e,(value_source _).top c (d.trans le),(value_source _).top g (k.trans le)]
  · have := trace_growth a m (hit x n) c l.le k
    omega

theorem app_eq_iff (n : ℕ) :
    (app x y).val n = (app x z).val n ↔ y.val (width x n) = z.val (width x n) := by
  constructor
  · intro e
    rcases lt_trichotomy (y.val (width x n)) (z.val (width x n)) with l|r|l
    · exact False.elim ((strict_at _ _ _ n l).ne e)
    · exact r
    · exact False.elim ((strict_at _ _ _ n l).ne e.symm)
  · intro h
    rw [translate,translate,h]

theorem app_top_iff (n : ℕ) :
    (app x y).val n = 2^n ↔ y.val (width x n) = 2^(width x n) := by
  have h := app_eq_iff x y top n
  rw [app_top] at h
  exact h

theorem gen_level_iff (n : ℕ) :
    (app x gen).val n = (app y gen).val n ↔ x.val n = y.val n := by
  rw [app_at,app_at]
  refine ⟨fun h => ?_,fun e => by rw [e]⟩
  rw [←prev_first (range x n),show value (2^n) (x.val n) 1 = value (2^n) (y.val n) 1 from h,
    prev_first (range y n)]

theorem comp_eq_iff (n : ℕ) :
    (comp x y).val n = (comp x z).val n ↔ y.val (width x n) = z.val (width x n) := by
  rw [←gen_level_iff,comp_gen,comp_gen,app_eq_iff,gen_level_iff]

def pin (k : ℕ) := word (dyadic k)

theorem pin_at (k n : ℕ) : (pin k).val n = 2^n ↔ n ≤ k := by
  change evalL n (dyadic k) = 2^n ↔ _
  rcases le_total n k with b|b
  · rw [iff_true_intro b,iff_true]
    apply (eval_dvd _ b).mp
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) le_rfl]
    exact pow_dvd_pow 2 b
  · rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by decide) b)]
    exact ⟨fun h => ((Nat.pow_right_injective (by decide : 2 ≥ 2)) h).symm.le,
      fun e => by rw [le_antisymm b e]⟩

theorem image_at (k n : ℕ) : (app x (pin k)).val n = 2^n ↔ width x n ≤ k := by
  rw [app_top_iff,pin_at]

theorem width_mono : Monotone (width x) := by
  intro i n l
  rw [←image_at]
  exact earlier (app x (pin (width x n))) top l ((image_at x _ _).mpr le_rfl)

theorem width_comp (n : ℕ) : width (comp x y) n = width y (width x n) := by
  have a (k : ℕ) : width (comp x y) n ≤ k ↔ width y (width x n) ≤ k := by
    rw [←image_at,comp_app,app_top_iff,image_at]
  exact le_antisymm ((a _).mpr le_rfl) ((a _).mp le_rfl)

@[simp] theorem width_top (n : ℕ) : width top n = n :=
  width_eq _ (firstHit_top_row (Nat.two_pow_pos n))

theorem width_app (n : ℕ) : width x (width (app x y) n) = width y (width x n) := by
  rw [←width_comp,square,width_comp]

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.translate
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.app_eq_iff
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.comp_eq_iff
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.width_comp
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.width_app
