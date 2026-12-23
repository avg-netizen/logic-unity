import LogicUnity.CrossRepo.DotWitnessReverseGap
import LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins

namespace LogicUnity.CrossRepo.DotWitnessReverseCarryHidden

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapePointwise
open DotWitnessReverseThinBarrier DotWitnessReverseCarryOrigins
open DotWitnessReverseGap (nat_expands)

/-- If an actual word hits a dyadic boundary on any noninitial
admitted source label, all later source labels map at or above the
doubling bound. This applies without assuming row pin membership. -/
theorem named_dyadic_image_barrier (H : Leveled) (w : (initial H).A)
    {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {i j n : ℕ} (I : 0 < i) (IJ : i < j) (J : j < xs.length)
    (Image : (initial H).act w (read xs i) = 2^n) :
    2*2^n ≤ (initial H).act w (read xs j) := by
  by_contra! Bad
  have S : i+1 ≤ j := Nat.succ_le_of_lt IJ
  obtain ⟨c,C,T⟩ := admitted_neighbors_linked X i I (S.trans_lt J)
  have L := read_lt X.sorted (Nat.lt_succ_self i) (S.trans_lt J)
  have U : read xs (i+1) ≤ read xs j := S.eq_or_lt.elim
    (fun e => by rw [e]) (fun d => (read_lt X.sorted d J).le)
  obtain ⟨L',H'⟩ := origin_must_land_in_band H w C (read_lt X.sorted IJ J)
    (T.raise C L U) (Image.symm ▸ le_rfl) Bad
  rw [Image] at H'
  exact H'.not_ge L'

/-- The marked first-carry origin must lie at an unnamed source
value, unless it is the initial source value. -/
theorem first_carry_hides_noninitial_origin (H : Leveled) (w : (initial H).A)
    {P : Pat} {xs : List ℕ} (X : Admitted P xs) {i j n c : ℕ}
    (IJ : i < j) (J : j < xs.length)
    (C : c < read xs i) (T : Triple c (read xs i) (read xs j))
    (Owner : (initial H).act w (read xs i) = 2^n+1)
    (Short : (initial H).act w (read xs j) < 2*2^n) :
    ∀ l, 0 < l → l < xs.length → read xs l ≠ c := by
  have O : 2^n ≤ (initial H).act w (read xs i) := Owner.symm ▸ Nat.le_succ _
  obtain ⟨A,B⟩ := origin_must_land_in_band H w C (read_lt X.sorted IJ J) T O Short
  rw [Owner] at B
  have E : (initial H).act w c = 2^n := by omega
  intro l L LB Q
  have LI : l < i := by
    by_contra! K
    rcases K.eq_or_lt with E'|K'
    · rw [←E'] at Q
      exact C.ne Q.symm
    · exact (read_lt X.sorted K' LB).not_ge (Q.symm ▸ C.le)
  apply Short.not_ge (named_dyadic_image_barrier H w X L (LI.trans IJ) J _)
  rw [Q,E]

theorem first_carry_origin_immediate (H : Leveled) (w : (initial H).A)
    {n c a u : ℕ} (C : c < a) (A : a < u) (T : Triple c a u)
    (Owner : (initial H).act w a = 2^n+1)
    (Short : (initial H).act w u < 2*2^n) : c+1 = a := by
  have O : 2^n ≤ (initial H).act w a := Owner.symm ▸ Nat.le_succ _
  obtain ⟨L,_⟩ := origin_must_land_in_band H w C A T O Short
  have V := nat_expands ((initial H).act_strictMono w) C.le
  rw [Owner] at V
  omega

/-- A positive value has a greatest dyadic divisor, with exponent
at least one when the value is even. -/
theorem exact_dyadic_divisor {a : ℕ} (P : 0 < a) (Even : 2 ∣ a) :
    ∃ n, 0 < n ∧ 2^n ∣ a ∧ ¬ 2^(n+1) ∣ a := by
  classical
  have Missing : ∃ m, ¬ (2:ℕ)^m ∣ a := ⟨a, Nat.not_dvd_of_pos_of_lt P Nat.lt_two_pow_self⟩
  let b := Nat.find Missing
  have H : ¬ (2:ℕ)^b ∣ a := Nat.find_spec Missing
  have B : 1 < b := by
    by_contra! B
    rcases show b = 0 ∨ b = 1 by omega with Z|Z
    · rw [Z,pow_zero] at H
      exact H (one_dvd _)
    · rw [Z,pow_one] at H
      exact H Even
  have E : b-1+1 = b := by omega
  refine ⟨b-1,by omega,?_,E.symm ▸ H⟩
  by_contra D
  exact (Nat.find_min Missing (show b-1 < Nat.find Missing by change b-1 < b; omega)) D

/-- The even lower pin has a canonical triple origin at least two
indices below it, by the sharp aligned gap law. This makes a reply
below the doubling threshold impossible in the first carry slot. -/
theorem first_carry_lower_pin_odd (H : Leveled) (w : (initial H).A)
    {P : Pat} {xs : List ℕ} (X : Admitted P xs) {i j n : ℕ}
    (I : 0 < i) (IJ : i < j) (J : j < xs.length)
    (Owner : (initial H).act w (read xs i) = 2^n+1)
    (Short : (initial H).act w (read xs j) < 2*2^n) :
    ¬ 2 ∣ read xs i := by
  intro Even
  have Pos : 0 < read xs i := (Nat.zero_le _).trans_lt (read_lt X.sorted I (IJ.trans J))
  obtain ⟨m,M,D,Exact⟩ := exact_dyadic_divisor Pos Even
  have Q : (2:ℕ)^m ≤ read xs i := Nat.le_of_dvd Pos D
  have Q' : 1 < (2:ℕ)^m := Nat.one_lt_two_pow M.ne'
  have L := aligned_later_bound X I IJ J Pos D
  have C : read xs i - 2^m < read xs i := by omega
  have A : read xs i < read xs i+2^m := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have Trip := (odd_multiple_attains Pos D Exact).raise C A L
  have E := first_carry_origin_immediate H w C (read_lt X.sorted IJ J) Trip Owner Short
  omega

#print axioms first_carry_origin_immediate
#print axioms exact_dyadic_divisor
#print axioms first_carry_lower_pin_odd
#print axioms named_dyadic_image_barrier
#print axioms first_carry_hides_noninitial_origin

end LogicUnity.CrossRepo.DotWitnessReverseCarryHidden
