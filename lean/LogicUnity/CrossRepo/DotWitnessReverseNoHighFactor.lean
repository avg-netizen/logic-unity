import LogicUnity.CrossRepo.DotWitnessReversePairResidue

namespace LogicUnity.CrossRepo.DotWitnessReverseNoHighFactor

open Proofs.III25
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppMovingObserver RealizeTapePointwise

private theorem long_period {N b : ℕ} {t : LTerm} (A : actN N t b < N) :
    ∃ q, 2^b < q ∧ FirstHit (2^N) (evalL N t) q := by
  obtain ⟨P,L⟩ := evalL_range N t
  obtain ⟨q,Q⟩ := firstHit_any_row P L
  have d := ((topColumn_iff_periods_dvd (2^N)).mp (dyadic_top N) _ _ P L Q)
  obtain ⟨m,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  refine ⟨_,?_,Q⟩
  by_contra! B
  have M : m ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp B
  have Ht : evalL N (.dot t (dyadic b)) = 2^N := (action_zero Q b).mpr (pow_dvd_pow 2 M)
  exact A.not_ge ((sigN_zero (.dot t (dyadic b)) le_rfl).mp Ht)

/-- The simplest proposed lift factorization is literally false
at sufficiently high observation heights. Adding one high bit to
a low word is not always left application by a high-critical word,
even when the low residue has exactly two zero bits. This does not
decide comparison of the two words' actions. -/
theorem no_literal_high_factor (H : Leveled) {b x : ℕ} (X : 2 ≤ x) (S : x < 2^b) :
    ∃ N, b < N ∧ ∀ v : LTerm, b ≤ sigN N v →
      evalL N (.dot v (shiftWord (x-1))) ≠ 2^b+x := by
  let h := (2:ℕ)^b
  let t := shiftWord (h-1)
  let u := shiftWord h
  let N := (max (action H t b) (action H u b)) + b + 3
  have B : b+1 < N := by dsimp [N]; omega
  have Hp : 0 < h := Nat.two_pow_pos _
  have HN : 2*h < 2^N := by
    have Z := Nat.pow_lt_pow_right (a := 2) (by decide) B
    rwa [pow_succ,Nat.mul_comm] at Z
  have Tin : evalL N t = h := numeral_at Hp (by omega)
  have Uin : evalL N u = h+1 := by
    unfold u
    rw [shiftWord_eval,positiveResidue_identity (by omega) (by omega)]
  have ta : actN N t b < N := by
    change sigN N (.dot t (dyadic b)) < N
    rw [sigN_agrees H]
    change min N (action H t b) < N
    apply lt_of_le_of_lt (min_le_right ..)
    dsimp [N]
    omega
  have ua : actN N u b < N := by
    change sigN N (.dot u (dyadic b)) < N
    rw [sigN_agrees H]
    change min N (action H u b) < N
    apply lt_of_le_of_lt (min_le_right ..)
    dsimp [N]
    omega
  obtain ⟨q,Q,Qt⟩ := long_period ta
  obtain ⟨r,R,Rt⟩ := long_period ua
  rw [Tin] at Qt
  rw [Uin] at Rt
  have first9 := (value_source (2^N)).first (show 0<h+1 by omega) (show h+1<2^N by omega)
  have growth9 := trace_growth (show 0<h+1 by omega) (show h+1<2^N by omega)
    Rt (show 0<1 by decide) (show 1≤h+1 by omega) (show h+1≤r by omega)
  rw [first9] at growth9
  have second8 : value (2^N) h 2 = value (2^N) (h+1) (h+1) := by
    rw [show (2:ℕ)=1+1 by rfl,(value_source _).next Hp (show h<2^N by omega)
      (show 0<1 by decide) (show 1<2^N by omega),
      (value_source _).first Hp (show h<2^N by omega)]
  have gx := trace_growth Hp (show h<2^N by omega) Qt (show 0<2 by decide) X
    (show x≤q by omega)
  rw [second8] at gx
  have Sx : evalL N (shiftWord (x-1)) = x := numeral_at (by omega) (by omega)
  refine ⟨N,by omega,?_⟩
  intro v V Bad
  let a := evalL N v
  have div : h ∣ a := (sigN_at_table v (show b≤N by omega)).mp V
  change value (2^N) a (evalL N (shiftWord (x-1))) = h+x at Bad
  rw [Sx] at Bad
  have apos : 0<a := (evalL_range N v).1
  have ale : a≤2^N := (evalL_range N v).2
  rcases ale.eq_or_lt with Top|Lt
  · rw [Top,(value_source _).top (show 0<x by omega) (show x≤2^N by omega)] at Bad
    omega
  obtain ⟨m,Am⟩ := div
  have mp : 0<m := by
    apply Nat.pos_of_ne_zero
    intro Z
    rw [Z,mul_zero] at Am
    exact apos.ne' Am
  rcases (show 1 ≤ m from mp).eq_or_lt with M|M
  · rw [←M,mul_one] at Am
    rw [Am] at Bad
    omega
  · have L : 2*h ≤ a := by
      rw [Am,Nat.mul_comm 2 h]
      exact Nat.mul_le_mul_left h (Nat.succ_le_of_lt M)
    have V := (value_range apos ale (show 0<x by omega) (show x≤2^N by omega)).2.2 Lt
    rw [Bad] at V
    omega

#print axioms no_literal_high_factor

end LogicUnity.CrossRepo.DotWitnessReverseNoHighFactor
